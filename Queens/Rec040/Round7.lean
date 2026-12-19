module

public import Queens.Rec040.RoundDefs
public import Queens.Chunks
public import Queens.Rec040.Round6

@[expose] public section

/-! # Record 040: the rows round the corners `W[105]` to `W[119]` of the White Queen -/

namespace Rec040

set_option maxHeartbeats 10000000 in
theorem round7 : ((R.drop 105).take 15).all roundP = true := by
  apply Queens.Chunks.all_take_rows
  intro j hj; interval_cases j <;> decide +kernel

end Rec040
