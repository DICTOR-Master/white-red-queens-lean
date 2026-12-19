module

public import Queens.Rec040.RoundDefs
public import Queens.Chunks
public import Queens.Rec040.Round0

@[expose] public section

/-! # Record 040: the rows round the corners `W[15]` to `W[29]` of the White Queen -/

namespace Rec040

set_option maxHeartbeats 10000000 in
theorem round1 : ((R.drop 15).take 15).all roundP = true := by
  apply Queens.Chunks.all_take_rows
  intro j hj; interval_cases j <;> decide +kernel

end Rec040
