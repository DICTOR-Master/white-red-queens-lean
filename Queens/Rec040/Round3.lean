module

public import Queens.Rec040.RoundDefs
public import Queens.Chunks
public import Queens.Rec040.Round2

@[expose] public section

/-! # Record 040: the rows round the corners `W[45]` to `W[59]` of the White Queen -/

namespace Rec040

set_option maxHeartbeats 10000000 in
theorem round3 : ((R.drop 45).take 15).all roundP = true := by
  apply Queens.Chunks.all_take_rows
  intro j hj; interval_cases j <;> decide +kernel

end Rec040
