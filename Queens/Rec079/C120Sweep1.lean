module

public import Queens.Rec079.C120Pair
public import Queens.Chunks
public import Queens.Rec079.C120Sweep0

@[expose] public section

/-! # Record 079: the sweep over all ordered pairs of corners, chunk 1 (the 60 corners of `L8_1` against all 600) -/

namespace Rec079

set_option maxHeartbeats 10000000 in
theorem sweep1 : (L8_1.all fun v => C120.all fun w => pairOK v w) = true := by
  apply Queens.Chunks.all_of_rows _ _ 60 (by decide +kernel)
  intro j hj; interval_cases j <;> decide +kernel

end Rec079
