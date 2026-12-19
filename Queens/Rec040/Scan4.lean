module

public import Queens.Rec040.Defs
public import Queens.Chunks
public import Queens.Rec040.Scan3

@[expose] public section

/-! # Record 040: the cell and edge rows for the 60 corners of `L8_4` (each against all 600 and all 120) -/

namespace Rec040

open Rec079

set_option maxHeartbeats 10000000 in
theorem scan4 : (L8_4.zip tabF4).all (fun p => rowOK p.1 p.2) = true := by
  apply Queens.Chunks.all_of_rows _ _ 60 (by decide +kernel)
  intro j hj; interval_cases j <;> decide +kernel

end Rec040
