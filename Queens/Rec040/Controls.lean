module

public import Queens.Rec040.Main

@[expose] public section

/-! # Record 040: controls (each a perturbed statement, refuted by the same kind of check) -/

namespace Rec040

open Rec079

/-- the first corner of the Red Queen, `(0, 0, 2, 2)` -/
def n0 : Q8 := ⟨0, 0, 0, 0, 2, 0, 2, 0⟩

/-- Cells: the centre factor is 4, not 2 (`sumQ = n`, not `2 n`). -/
theorem ctrl_centre : sumQ (W.filter (onCell n0)) ≠ smul8 (2, 0) n0 := by decide +kernel

/-- Cells: the hyperplane through the centre parallel to the cell (`dot8 = 0`) does not hold four corners. -/
theorem ctrl_cell_level : (W.filter fun w => dot8 n0 w == (0, 0)).length ≠ 4 := by decide +kernel

/-- Edges: sharing two corners (an edge of the White Queen) does not make an edge of the Red Queen. -/
theorem ctrl_share_two : (W.filter fun w => onCell n0 w && onCell ⟨0, 0, 2, -1, 1, 0, 1, 1⟩ w).length = 2 ∧
    d2 n0 ⟨0, 0, 2, -1, 1, 0, 1, 1⟩ ≠ E2 := by decide +kernel

/-- Edges: with the squared edge perturbed by 1 there are not four neighbours. -/
theorem ctrl_degree : (C120.filter fun m => d2 n0 m == E2 + (1, 0)).length ≠ 4 := by decide +kernel

/-- Cells: the dodecahedron matching fails with the factor 1 in place of `2 − φ`. -/
theorem ctrl_dod : matchOK dod (rqCell w0) (fD.getD 0 []) (1, 0) (1, 0) = false := by decide +kernel

/-- Pentagons: the five cells round the first edge do not match the pentagon with the factor 1. -/
theorem ctrl_pent : matchOK pent ((tabNb.getD 0 []).getD 0 (q0, [], [])).2.1
    ((tabNb.getD 0 []).getD 0 (q0, [], [])).2.2 (1, 0) (1, 0) = false := by decide +kernel

/-- Layers: perturbed count lists are refuted. -/
theorem ctrl_corner_layers : levC.map (fun h => (C120.filter fun n => dot8 n w0 == h).length) ≠
    [20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 21] := by decide +kernel

theorem ctrl_corner_layers_order : levC.map (fun h => (C120.filter fun n => dot8 n w0 == h).length) ≠
    [20, 20, 30, 60, 60, 60, 60, 20, 20, 60, 60, 60, 30, 20, 20] := by decide +kernel

theorem ctrl_cell_layers : levW.map (fun h => (W.filter fun w => dot8 w w0 == h).length) ≠
    [1, 12, 20, 12, 30, 12, 20, 12, 2] := by decide +kernel

/-- White Queen: with the squared edge perturbed there are not twelve neighbours. -/
theorem ctrl_wq_degree : (W.filter fun u => d2 w0 u == wE2 + (1, 0)).length ≠ 12 := by decide +kernel

end Rec040
