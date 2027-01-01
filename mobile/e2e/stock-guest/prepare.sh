#!/bin/sh
# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
revision=179bd99feaee0950bfd694c710d404fdece4d9a2
repository=${1:-$root/target/bench/leanvm.git}
dest=$root/target/stock-guest-source
mkdir -p "$root/target"
exec 9>"$root/target/stock-guest-prepare.lock"
flock 9
stamp=$(cat "$here/fixture.patch" "$0" | git hash-object --stdin)
if test -f "$dest/.prepared-$stamp"; then exit 0; fi
work=$(mktemp -d "$root/target/stock-guest-source.XXXXXX")
git -C "$repository" archive --format=tar -o "$work/source.tar" "$revision"
tar -xf "$work/source.tar" -C "$work"
patch --batch --directory="$work" -p1 < "$here/fixture.patch"
touch "$work/.prepared-$stamp"
if test -e "$dest"; then mv "$dest" "$work.previous"; fi
mv "$work" "$dest"
