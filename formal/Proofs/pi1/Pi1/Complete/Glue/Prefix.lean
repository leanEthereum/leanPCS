-- New here: the verifier's prefix on the honest stream (`PrefixRun`).
module

public import Pi1.Complete.Glue.Prefix.Main

/-!
# The verifier's prefix on the honest stream

**`Pi1.Complete.Glue.prefixRun_of : FlockComplete → readsAgree = true → flushesAgree = true → PrefixRun`**: on the
honest stages the verifier's prefix (`reduceCombined`) reads what the writer wrote, every value it requires zero is
zero, and it returns the honest output.

* `Prefix/Steps`: the verifier's reads and draws at the reader of a written stream, the row counts and their range
  checks;
* `Prefix/Sizes`: the honest trace's shape facts (valid, its counts in range, the deployment's heights);
* `Prefix/Form`: `reduceRels` and `reduceCombined` as their reads and draws, then a pure function
  (`Pi1.Hazard.reduceRels_eq_nf`, `reduceCombined_eq_nf`, `outE`);
* `Prefix/Run`: the honest writer's phases written out (`frontA_run`, `backPre_run`);
* `Prefix/Congr`: the pure relations depend on a shape through its heights and logarithms (`SameKey`);
* `Prefix/Main`: the output is the honest one (`outE_honest`), and `prefixRun_of`.
-/
