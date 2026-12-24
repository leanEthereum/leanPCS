-- New here: the lincheck's first sum on the honest `q_flock` (`LinInitHolds`).
module

public import Pi1.Complete.Core.Flock.Rows.Main

/-!
# The rows on `q_flock`

One honest block's words (`Rows.Words`), its `A₀ z`, `B₀ z` word by word (`Rows.ABDefs`, `Rows.AB`), the block's linear
part bit by bit (`Rows.Linear`), every row's parities as those bits (`Rows.Block`: `rowBits`), and on every block of
`q_flock` (`Rows.Main`: `rowsAt_qflock`, **`linInitHolds`**).
-/
