module

public import Mathlib

@[expose] public section

/-!
# The White Queen and the Red Queen: the 120-cell built from the 600-cell (statements)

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

/-- Points of 4-space and of 3-space, as coordinate vectors. -/
abbrev R4 := Fin 4 → ℝ
abbrev R3 := Fin 3 → ℝ

/-- The golden ratio `φ = (1 + √5)/2`. -/
local notation "φ" => Real.goldenRatio

/-- The squared Euclidean distance. -/
def sqDist {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- The Euclidean inner product in 4-space. -/
def inner4 (x y : R4) : ℝ := ∑ i, x i * y i

/-- The centre (mean) of a finite set of points. -/
noncomputable def centroid (s : Finset R4) : R4 := (s.card : ℝ)⁻¹ • ∑ x ∈ s, x

/-- The point `x` with its coordinates reordered by `σ` (coordinate `i` becomes `x (σ i)`) and the signs changed in
the positions where `ε` is true. -/
def signedPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if ε i then -x (σ i) else x (σ i)

/-- All sign changes of `x`. -/
noncomputable def signChanges {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  univ.image fun ε => signedPerm 1 ε x

/-- All sign changes of all orderings of `x`. -/
noncomputable def allOrderings {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  (univ ×ˢ univ).image fun p : Equiv.Perm (Fin n) × (Fin n → Bool) => signedPerm p.1 p.2 x

/-- All sign changes of the even orderings of `x`. -/
noncomputable def evenOrderings {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  ((univ.filter fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1) ×ˢ univ).image
    fun p : Equiv.Perm (Fin n) × (Fin n → Bool) => signedPerm p.1 p.2 x

/-! ### The White Queen -/

/-- **The White Queen**: the 120 corners of the regular 600-cell of circumradius 1. -/
noncomputable def whiteQueen : Finset R4 :=
  allOrderings ![1, 0, 0, 0] ∪ signChanges ![1 / 2, 1 / 2, 1 / 2, 1 / 2] ∪
    evenOrderings ![φ / 2, 1 / 2, 1 / (2 * φ), 0]

/-- **Her cells**: the sets of four of her corners pairwise at distance `1/φ`. -/
noncomputable def whiteCells : Finset (Finset R4) :=
  (whiteQueen.powersetCard 4).filter fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → sqDist a b = (1 / φ) ^ 2

/-- The edge graph of the White Queen: two corners are joined when they are at distance `1/φ`. -/
def whiteGraph : SimpleGraph whiteQueen :=
  SimpleGraph.fromRel fun x y => sqDist (x : R4) y = (1 / φ) ^ 2

noncomputable instance : DecidableRel whiteGraph.Adj := Classical.decRel _

/-- The corner `(1, 0, 0, 0)`. -/
def corner0 : R4 := ![1, 0, 0, 0]

/-! ### The Red Queen -/

/-- **The Red Queen**: the centres of the cells of the White Queen. -/
noncomputable def redQueen : Finset R4 := whiteCells.image centroid

/-- The edge graph of the Red Queen: two corners are joined when they are at distance `1/4`. -/
def redQueenGraph : SimpleGraph redQueen :=
  SimpleGraph.fromRel fun x y => sqDist (x : R4) y = (1 / 4) ^ 2

noncomputable instance : DecidableRel redQueenGraph.Adj := Classical.decRel _

/-- The face of the Red Queen at an edge `e` of the White Queen: the centres of the cells containing `e`. -/
noncomputable def redFace (e : Sym2 whiteQueen) : Finset R4 :=
  (whiteCells.filter fun s => ∀ x ∈ e, (x : R4) ∈ s).image centroid

/-- **The faces of the Red Queen**, one at each edge of the White Queen. -/
noncomputable def redFaces : Finset (Finset R4) :=
  whiteGraph.edgeFinset.image redFace

/-- The cell of the Red Queen at a corner `w` of the White Queen: the centres of the cells containing `w`. -/
noncomputable def redCell (w : R4) : Finset R4 := (whiteCells.filter fun s => w ∈ s).image centroid

/-- Five points `p 0, …, p 4` in cyclic order with all sides `a` and all diagonals `φ a`: a regular pentagon of side
`a` (these ten distances determine it up to congruence). -/
def IsRegularPentagon (P : Finset R4) (a : ℝ) : Prop :=
  ∃ p : Fin 5 → R4, Function.Injective p ∧ univ.image p = P ∧
    ∀ i, sqDist (p i) (p (i + 1)) = a ^ 2 ∧ sqDist (p i) (p (i + 2)) = (φ * a) ^ 2

/-- The model regular dodecahedron (edge `2/φ`): the 8 points `(±1, ±1, ±1)` and the 12 points with coordinates
`0, ±1/φ, ±φ` in a cyclic ordering of the positions. -/
noncomputable def dodecahedron : Finset R3 :=
  signChanges ![1, 1, 1] ∪ evenOrderings ![0, 1 / φ, φ]

/-- `P` is similar to the model `M`, with factor `k`: a bijection from `M` onto `P` that multiplies every distance
by `k`. -/
def IsSimilarTo (P : Finset R4) (M : Finset R3) (k : ℝ) : Prop :=
  ∃ f : R3 → R4, Set.BijOn f M P ∧ ∀ x ∈ M, ∀ y ∈ M, sqDist (f x) (f y) = k ^ 2 * sqDist x y

/-! ### Statements: the White Queen -/

/-- The White Queen has 120 corners, all on the unit sphere. -/
theorem whiteQueen_card : whiteQueen.card = 120 ∧ ∀ x ∈ whiteQueen, inner4 x x = 1 := by
  sorry

/-- No two corners of the White Queen are closer than `1/φ`. -/
theorem whiteQueen_dist_ge : ∀ x ∈ whiteQueen, ∀ y ∈ whiteQueen, x ≠ y → (1 / φ) ^ 2 ≤ sqDist x y := by
  sorry

/-- **The White Queen has 600 cells.** -/
theorem whiteCells_card : whiteCells.card = 600 := by
  sorry

/-! ### Statements: the Red Queen -/

/-- **The Red Queen has 600 corners**, the centres of the 600 cells. -/
theorem redQueen_card : redQueen.card = 600 := by
  sorry

/-- No two corners of the Red Queen are closer than `1/4`. -/
theorem redQueen_dist_ge : ∀ x ∈ redQueen, ∀ y ∈ redQueen, x ≠ y → (1 / 4) ^ 2 ≤ sqDist x y := by
  sorry

/-- **The Red Queen has 1200 edges** (pairs of corners at the least distance `1/4`). -/
theorem redQueen_edges : redQueenGraph.edgeFinset.card = 1200 := by
  sorry

/-- **The Red Queen has 720 faces.** -/
theorem redFaces_card : redFaces.card = 720 := by
  sorry

/-- **Each face is a regular pentagon** of side `1/4`. -/
theorem redFace_pentagon : ∀ P ∈ redFaces, IsRegularPentagon P (1 / 4) := by
  sorry

/-- **Each face lies in exactly two cells** of the Red Queen. -/
theorem redFace_two_cells : ∀ P ∈ redFaces, (whiteQueen.filter fun w => P ⊆ redCell w).card = 2 := by
  sorry

/-- **The Red Queen has 120 cells**, one at each corner of the White Queen. -/
theorem redCells_card : (whiteQueen.image redCell).card = 120 := by
  sorry

/-- **Each cell is a regular dodecahedron** of edge `1/4` (the model, of edge `2/φ`, scaled by `φ/8`), with its
centre on the ray to its corner `w` of the White Queen. -/
theorem redCell_dodecahedron : ∀ w ∈ whiteQueen,
    (redCell w).card = 20 ∧ IsSimilarTo (redCell w) dodecahedron (φ / 8) ∧
      centroid (redCell w) = ((2 + 3 * φ) / 8) • w := by
  sorry

/-! ### Statements: the layers along a corner -/

/-- **Fifteen layers of the Red Queen** along the corner `corner0` of the White Queen. -/
theorem redQueen_layers : corner0 ∈ whiteQueen ∧
    ∃ h : Fin 15 → ℝ, StrictAnti h ∧ (∀ x ∈ redQueen, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, (redQueen.filter fun x => inner4 x corner0 = h i).card =
        ![20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20] i := by
  sorry

/-- **Nine layers of the White Queen** along her corner `corner0`. -/
theorem whiteQueen_layers : corner0 ∈ whiteQueen ∧
    ∃ h : Fin 9 → ℝ, StrictAnti h ∧ (∀ x ∈ whiteQueen, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, (whiteQueen.filter fun x => inner4 x corner0 = h i).card = ![1, 12, 20, 12, 30, 12, 20, 12, 1] i := by
  sorry

end Queens
