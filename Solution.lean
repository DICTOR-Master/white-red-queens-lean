module

public import Mathlib
public import Queens.Statement
public import Queens.Proofs

@[expose] public section

/-!
# The White Queen and the Red Queen: the 120-cell built from the 600-cell (proved)

**The White Queen** (`whiteQueen`) is the regular 600-cell with its 120 corners at unit distance from the origin, in
the standard coordinates: the 8 points `±eᵢ`, the 16 points `(±1/2, ±1/2, ±1/2, ±1/2)`, and the 96 points with
coordinates `±φ/2, ±1/2, ±1/(2φ), 0` in an even ordering of the positions (`φ` the golden ratio).
**Her cells** (`whiteCells`) are the sets of four of her corners pairwise at distance `1/φ`, her edge.

**The Red Queen** (`redQueen`) is the set of the centres of the White Queen's cells (`centroid`: the mean of a finite
set of points). The statements give her the counts and shapes of the regular 120-cell:
* she has 600 corners, and no two are closer than `1/4`; the graph joining corners at distance `1/4`
  (`redQueenGraph`) has 1200 edges;
* her faces (`redFaces`): round each edge of the White Queen (`whiteGraph`), the centres of the cells that contain
  that edge (`redFace`). There are 720; each is a regular pentagon of side `1/4` (`IsRegularPentagon`: five points
  in cyclic order with sides `a` and diagonals `φ a`, which determine a regular pentagon up to congruence);
* her cells (`redCell w`): round each corner `w` of the White Queen, the centres of the cells that contain `w`. There
  are 120; each is a regular dodecahedron (`IsSimilarTo` the model `dodecahedron`: a bijection from the model that
  multiplies all squared distances by one factor), with its centre on the ray to `w`; each face lies in exactly two
  of them.

**Layers.** Along the corner `corner0 = (1, 0, 0, 0)` of the White Queen, the heights `⟪x, corner0⟫` of the 600
corners of the Red Queen take fifteen values, with 20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20 corners
in turn; those of the 120 corners of the White Queen take nine values, with 1, 12, 20, 12, 30, 12, 20, 12, 1 corners.

Distances are compared through their squares (`sqDist`). Names: DICTO (the White Queen 600-cell and the Red Queen 120-cell,
2026).
-/

namespace Queens

open Finset

local notation "φ" => Real.goldenRatio

/-! ### Statements: the White Queen -/

/-- The White Queen has 120 corners, all on the unit sphere. -/
theorem whiteQueen_card : whiteQueen.card = 120 ∧ ∀ x ∈ whiteQueen, inner4 x x = 1 := by
  exact Queens.Proof.whiteQueen_card'

/-- No two corners of the White Queen are closer than `1/φ`. -/
theorem whiteQueen_dist_ge : ∀ x ∈ whiteQueen, ∀ y ∈ whiteQueen, x ≠ y → (1 / φ) ^ 2 ≤ sqDist x y := by
  exact Queens.Proof.whiteQueen_dist_ge'

/-- **The White Queen has 600 cells.** -/
theorem whiteCells_card : whiteCells.card = 600 := by
  exact Queens.Proof.whiteCells_card'

/-! ### Statements: the Red Queen -/

/-- **The Red Queen has 600 corners**, the centres of the 600 cells. -/
theorem redQueen_card : redQueen.card = 600 := by
  exact Queens.Proof.redQueen_card'

/-- No two corners of the Red Queen are closer than `1/4`. -/
theorem redQueen_dist_ge : ∀ x ∈ redQueen, ∀ y ∈ redQueen, x ≠ y → (1 / 4) ^ 2 ≤ sqDist x y := by
  exact Queens.Proof.redQueen_dist_ge'

/-- **The Red Queen has 1200 edges** (pairs of corners at the least distance `1/4`). -/
theorem redQueen_edges : redQueenGraph.edgeFinset.card = 1200 := by
  exact Queens.Proof.redQueen_edges'

/-- **The Red Queen has 720 faces.** -/
theorem redFaces_card : redFaces.card = 720 := by
  exact Queens.Proof.redFaces_card'

/-- **Each face is a regular pentagon** of side `1/4`. -/
theorem redFace_pentagon : ∀ P ∈ redFaces, IsRegularPentagon P (1 / 4) := by
  exact Queens.Proof.redFace_pentagon'

/-- **Each face lies in exactly two cells** of the Red Queen. -/
theorem redFace_two_cells : ∀ P ∈ redFaces, (whiteQueen.filter fun w => P ⊆ redCell w).card = 2 := by
  exact Queens.Proof.redFace_two_cells'

/-- **The Red Queen has 120 cells**, one at each corner of the White Queen. -/
theorem redCells_card : (whiteQueen.image redCell).card = 120 := by
  exact Queens.Proof.redCells_card'

/-- **Each cell is a regular dodecahedron** of edge `1/4` (the model, of edge `2/φ`, scaled by `φ/8`), with its
centre on the ray to its corner `w` of the White Queen. -/
theorem redCell_dodecahedron : ∀ w ∈ whiteQueen,
    (redCell w).card = 20 ∧ IsSimilarTo (redCell w) dodecahedron (φ / 8) ∧
      centroid (redCell w) = ((2 + 3 * φ) / 8) • w := by
  exact Queens.Proof.redCell_dodecahedron'

/-! ### Statements: the layers along a corner -/

/-- **Fifteen layers of the Red Queen** along the corner `corner0` of the White Queen. -/
theorem redQueen_layers : corner0 ∈ whiteQueen ∧
    ∃ h : Fin 15 → ℝ, StrictAnti h ∧ (∀ x ∈ redQueen, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, (redQueen.filter fun x => inner4 x corner0 = h i).card =
        ![20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20] i := by
  exact Queens.Proof.redQueen_layers'

/-- **Nine layers of the White Queen** along her corner `corner0`. -/
theorem whiteQueen_layers : corner0 ∈ whiteQueen ∧
    ∃ h : Fin 9 → ℝ, StrictAnti h ∧ (∀ x ∈ whiteQueen, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, (whiteQueen.filter fun x => inner4 x corner0 = h i).card = ![1, 12, 20, 12, 30, 12, 20, 12, 1] i := by
  exact Queens.Proof.whiteQueen_layers'

end Queens
