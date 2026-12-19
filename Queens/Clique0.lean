module

public import Queens.CliqueDefs
public import Queens.Chunks
public import Queens.Rec040.Round7

@[expose] public section

/-! # The clique check round the corners `W[0]` to `W[14]` of the White Queen -/

namespace Queens.Proof

open Rec040

set_option maxHeartbeats 10000000 in
theorem clique0 : ((R.drop 0).take 15).all cliqueRow = true := by
  apply Queens.Chunks.all_take_rows
  intro j hj; interval_cases j <;> decide +kernel

end Queens.Proof
