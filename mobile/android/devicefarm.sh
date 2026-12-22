#!/bin/bash
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
# Run phone_job.sh (or JOB) on one AWS Device Farm Android phone and print its output.
#   APP=any.apk sh mobile/android/devicefarm.sh DEVICE_ARN OUTDIR FILE... [BINS="..."]
#   APP=any.apk JOB=mobile/android/leanvm_job.sh BIN=leanvm_base sh mobile/android/devicefarm.sh DEVICE_ARN OUTDIR \
#     leanvm_base TRACE/bytecode.bin TRACE/columns.bin TRACE/meta.txt
# DEVICE_ARN: from `aws devicefarm list-devices --region us-west-2`. APP: any APK (Device Farm's custom-environment
# Appium Node test needs an app under test; the benchmark itself is pushed and run with adb). PROJECT_ARN: an existing
# project, else one named lpq-bench is created. Budget guard: it refuses unless at least MIN_TRIAL (100) free trial
# minutes remain, and a job times out after 15 minutes.
set -euo pipefail
AWS=${AWS:-aws}; R=--region=us-west-2; DEV=$1; OUT=$2; shift 2
HERE=$(cd "$(dirname "$0")" && pwd)
: "${APP:?set APP to an APK}"
REM=$($AWS devicefarm get-account-settings $R --query accountSettings.trialMinutes.remaining --output text)
echo "trial minutes remaining: $REM"
awk "BEGIN{exit !($REM >= ${MIN_TRIAL:-100})}" || { echo "budget guard: fewer than ${MIN_TRIAL:-100} free minutes left"; exit 3; }
mkdir -p "$OUT"; W=$(mktemp -d); mkdir -p "$W/package/bin"
cp "$@" "$W/package/bin/"
{ [ -n "${BINS:-}" ] && echo "BINS=\"$BINS\""; [ -n "${BIN:-}" ] && echo "BIN=$BIN"
  [ -n "${CONFIGS:-}" ] && echo "CONFIGS=\"$CONFIGS\""; cat "${JOB:-$HERE/phone_job.sh}"; } > "$W/package/bin/run.sh"
printf '{"name":"lpqbench","version":"1.0.0","files":["bin"]}\n' > "$W/package/package.json"
(cd "$W" && tar czf lpqbench-1.0.0.tgz package && python3 -c "import zipfile; z=zipfile.ZipFile('tests.zip','w'); z.write('lpqbench-1.0.0.tgz'); z.close()")
cat > "$W/spec.yml" <<"YML"
version: 0.1
android_test_host: amazon_linux_2
phases:
  install:
    commands:
      - echo install
  test:
    commands:
      - cd $DEVICEFARM_TEST_PACKAGE_PATH && tar xzf *.tgz
      - for f in package/bin/*; do adb -s $DEVICEFARM_DEVICE_UDID push $f /data/local/tmp/ >/dev/null; done
      - adb -s $DEVICEFARM_DEVICE_UDID shell "chmod +x /data/local/tmp/*; cd /data/local/tmp; sh run.sh" 2>&1 | tee $DEVICEFARM_LOG_DIR/out.txt
artifacts:
  - $DEVICEFARM_LOG_DIR
YML
P=${PROJECT_ARN:-$($AWS devicefarm create-project $R --name lpq-bench --default-job-timeout-minutes 15 --query project.arn --output text)}
up() { # name type file -> arn
  local J A U S
  J=$($AWS devicefarm create-upload $R --project-arn "$P" --name "$1" --type "$2" --output json)
  A=$(echo "$J" | python3 -c 'import sys,json;print(json.load(sys.stdin)["upload"]["arn"])')
  U=$(echo "$J" | python3 -c 'import sys,json;print(json.load(sys.stdin)["upload"]["url"])')
  curl -sS -T "$3" "$U" >/dev/null
  for _ in $(seq 60); do S=$($AWS devicefarm get-upload $R --arn "$A" --query upload.status --output text)
    [ "$S" = SUCCEEDED ] && break; [ "$S" = FAILED ] && { echo "upload $1 failed" >&2; exit 4; }; sleep 3; done
  echo "$A"; }
APPA=$(up app.apk ANDROID_APP "$APP")
TP=$(up tests.zip APPIUM_NODE_TEST_PACKAGE "$W/tests.zip"); TS=$(up spec.yml APPIUM_NODE_TEST_SPEC "$W/spec.yml")
RUN=$($AWS devicefarm schedule-run $R --project-arn "$P" --app-arn "$APPA" --name "lpq $(date +%H%M%S)" \
  --device-selection-configuration "{\"filters\":[{\"attribute\":\"ARN\",\"operator\":\"IN\",\"values\":[\"$DEV\"]}],\"maxDevices\":1}" \
  --test "{\"type\":\"APPIUM_NODE\",\"testPackageArn\":\"$TP\",\"testSpecArn\":\"$TS\"}" \
  --execution-configuration jobTimeoutMinutes=15 --query run.arn --output text)
echo "run $RUN"
for _ in $(seq 120); do S=$($AWS devicefarm get-run $R --arn "$RUN" --query run.status --output text); [ "$S" = COMPLETED ] && break; sleep 15; done
J=$($AWS devicefarm list-jobs $R --arn "$RUN" --query "jobs[0].arn" --output text)
$AWS devicefarm list-artifacts $R --arn "$J" --type FILE --query "artifacts[?contains(name,'Customer Artifacts')].url" --output text |
  tr '\t' '\n' | while read -r u; do curl -sS -o "$OUT/customer.zip" "$u"; done
python3 -c "import zipfile,sys; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])" "$OUT/customer.zip" "$OUT/art"
cat "$(find "$OUT/art" -name out.txt | head -1)"
echo "trial minutes remaining: $($AWS devicefarm get-account-settings $R --query accountSettings.trialMinutes.remaining --output text)"
rm -r "$W"
