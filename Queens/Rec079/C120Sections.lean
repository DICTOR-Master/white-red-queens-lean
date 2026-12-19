module

public import Queens.Rec079.C120Sweep0
public import Queens.Rec079.C120Sweep1
public import Queens.Rec079.C120Sweep2
public import Queens.Rec079.C120Sweep3
public import Queens.Rec079.C120Sweep4
public import Queens.Rec079.C120Sweep5
public import Queens.Rec079.C120Sweep6
public import Queens.Rec079.C120Sweep7
public import Queens.Rec079.C120Sweep8
public import Queens.Rec079.C120Sweep9

@[expose] public section

/-!
# Record 079 (paper #89), Main Theorem (b), (c) and "Icosaxes, now exact": the sections of the 120-cell, exactly

On the 600 corners of the 120-cell of radius √8 (`C120`, `Rec079.C120Data`):

* `edge_min`: no two corners are closer than an edge, `E2 = (3 − √5)² = 20 − 12φ` (the edges are the closest pairs).
* **(c), Greater.** Corner-first (direction the corner `dC`, tip at height 8): above the layer of 12 corners at height
  `4 + 2φ` there are only the tip and the layer of 4 corners at `−2 + 6φ` (`cF_layers`); no edge crosses the height
  `4 + 2φ` (`no_cross_hG`), so the section there has exactly these 12 corners (`secG`, `cG_layer`); they match the
  regular tetrahedron cut at `x = 1/φ²` (the Greater Golden Cut Tetrahedron, `tgtGGCT`) by a bijection that multiplies
  every one of the 66 squared distances by `4 − 2φ = 2/φ²` (`cG_match`).
* **(c), Lesser.** Halfway between those two layers (`2 hLm = hG + h4`) the edges crossing are exactly the 12 edges
  `crossC` from the 12-layer to the 4-layer (`cross_hLm`, `crossC_ok`); their midpoints match the tetrahedron cut at
  `x = 1/(φ + 2) = 1/(φ√5)` (Lesser Golden Cut Tetrahedron) with one factor on all 66 squared distances (`cL_match`).
* **Icosaxes.** At height `4φ`, `φ/2` of the way from the centre to the tip, the section is a layer of 24 corners and no
  edge crosses (`icx_layer`, `no_cross_hI`); they match the octahedron cut at `x = 1/φ²` and Icosaxes (DICTO Solids v7,
  all orderings of `(±φ/2, ±1/2, 0)`, here doubled) with one factor on all 276 squared distances (`icx_match_oct`,
  `icx_match_v7`); in the paper's units (atlas of #65, circumradius² `φ⁴/2`) the factor is `3 − √5` (`icx_factor_atlas`).
* **(b).** Cell-first (direction `(1, 0, 0, 0)`): the layers `x₁ = 2` (30 corners) and `x₁ = √5` (20 corners) are
  consecutive (`bF_layers`); at the heights `2 + t(√5 − 2)`, `t = 1/φ²` and `t = 1/φ`, the edges crossing are exactly the
  60 edges `crossB` between them (`cross_hB1`, `cross_hB2`, `crossB_ok`), and the 60 crossing points match the
  dodecahedron cut at `x = 1/3` (Greater Golden Cut Dodecahedron) and at `x = 1/(φ + 3) = (7 − √5)/22` (Lesser) with one
  factor on all 1,770 squared distances (`bG_match`, `bL_match`).

Each match is a bijection of the two corner lists (`permOK`) with `k · |T_f(i) − T_f(j)|² = m · |S_i − S_j|²` for all
`i, j`, checked in `ℤ[φ]` and carried to `ℝ` by `matchOK_real`. A bijection of finite point sets that multiplies all
squared distances by one positive factor is a similarity; and the section of a convex polytope by a hyperplane is the
convex hull of its corners in the hyperplane and the points where its edges cross it. These two standard facts are used
as in the paper and are not formalised here.

With Claude (Anthropic).
-/

namespace Rec079

/-! ### All pairs -/

theorem allPairs : ∀ v ∈ C120, ∀ w ∈ C120, pairOK v w = true := by
  intro v hv w hw
  have hall : ∀ L : List Q8, (L.all fun v => C120.all fun w => pairOK v w) = true → v ∈ L → pairOK v w = true := by
    intro L hL hvL
    rw [List.all_eq_true] at hL
    exact List.all_eq_true.1 (hL v hvL) w hw
  simp only [C120, List.mem_append, or_assoc] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h
  exacts [hall _ sweep0 h, hall _ sweep1 h, hall _ sweep2 h, hall _ sweep3 h, hall _ sweep4 h, hall _ sweep5 h,
    hall _ sweep6 h, hall _ sweep7 h, hall _ sweep8 h, hall _ sweep9 h]

lemma d2_self (v : Q8) : d2 v v = (0, 0) := by
  simp [d2, sub8, dot8, gmul]

lemma pair_facts {v w : Q8} (h : pairOK v w = true) (hvw : v ≠ w) :
    glt E2 (d2 v w) = true ∨
      (d2 v w = E2 ∧ crosses dC hG v w = false ∧ crosses dC hI v w = false ∧
        (crosses dC hLm v w = true → (v, w) ∈ crossC) ∧ (crosses dF hB1 v w = true → (v, w) ∈ crossB) ∧
        (crosses dF hB2 v w = true → (v, w) ∈ crossB)) := by
  have hne : (v == w) = false := by simpa using hvw
  simp only [pairOK, hne, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, List.elem_iff] at h
  rcases h with h | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · intro hc; rcases h4 with h4 | h4
      · simp [hc] at h4
      · exact h4
    · intro hc; rcases h5 with h5 | h5
      · simp [hc] at h5
      · exact h5
    · intro hc; rcases h6 with h6 | h6
      · simp [hc] at h6
      · exact h6

lemma glt_E2_E2 : glt E2 E2 = false := by decide

/-- **No two corners are closer than an edge.** -/
theorem edge_min : ∀ v ∈ C120, ∀ w ∈ C120, v ≠ w → gval E2 ≤ gval (d2 v w) := by
  intro v hv w hw hvw
  rcases pair_facts (allPairs v hv w hw) hvw with h | ⟨h, -⟩
  · exact ((glt_iff _ _).1 h).le
  · rw [h]

lemma edge_ne {v w : Q8} (he : d2 v w = E2) : v ≠ w := by
  rintro rfl; rw [d2_self] at he; exact absurd he (by decide)

lemma edge_facts {v w : Q8} (hv : v ∈ C120) (hw : w ∈ C120) (he : d2 v w = E2) :
    crosses dC hG v w = false ∧ crosses dC hI v w = false ∧
      (crosses dC hLm v w = true → (v, w) ∈ crossC) ∧ (crosses dF hB1 v w = true → (v, w) ∈ crossB) ∧
      (crosses dF hB2 v w = true → (v, w) ∈ crossB) := by
  rcases pair_facts (allPairs v hv w hw) (edge_ne he) with h | ⟨-, h⟩
  · rw [he, glt_E2_E2] at h; exact absurd h (by decide)
  · exact h

lemma crosses_iff (d : Q8) (H : G) (v w : Q8) :
    crosses d H v w = true ↔ gval (hgt d v) < gval H ∧ gval H < gval (hgt d w) := by
  simp only [crosses, Bool.and_eq_true, glt_iff]

/-- **No edge crosses the height of the 12-corner layer (corner-first).** -/
theorem no_cross_hG : ∀ v ∈ C120, ∀ w ∈ C120, d2 v w = E2 →
    ¬ (gval (hgt dC v) < gval hG ∧ gval hG < gval (hgt dC w)) := by
  intro v hv w hw he hc
  have := (edge_facts hv hw he).1
  rw [← crosses_iff] at hc; rw [hc] at this; exact absurd this (by decide)

/-- **No edge crosses the height `4φ` of the 24-corner layer (corner-first).** -/
theorem no_cross_hI : ∀ v ∈ C120, ∀ w ∈ C120, d2 v w = E2 →
    ¬ (gval (hgt dC v) < gval hI ∧ gval hI < gval (hgt dC w)) := by
  intro v hv w hw he hc
  have := (edge_facts hv hw he).2.1
  rw [← crosses_iff] at hc; rw [hc] at this; exact absurd this (by decide)

/-- **The edges crossing the height halfway between the 12- and 4-corner layers are the listed 12.** -/
theorem cross_hLm : ∀ v ∈ C120, ∀ w ∈ C120, d2 v w = E2 →
    gval (hgt dC v) < gval hLm → gval hLm < gval (hgt dC w) → (v, w) ∈ crossC := by
  intro v hv w hw he h1 h2
  exact (edge_facts hv hw he).2.2.1 ((crosses_iff _ _ _ _).2 ⟨h1, h2⟩)

/-- **The edges crossing the heights at `1/φ²` and `1/φ` of the cell-first gap are the listed 60.** -/
theorem cross_hB1 : ∀ v ∈ C120, ∀ w ∈ C120, d2 v w = E2 →
    gval (hgt dF v) < gval hB1 → gval hB1 < gval (hgt dF w) → (v, w) ∈ crossB := by
  intro v hv w hw he h1 h2
  exact (edge_facts hv hw he).2.2.2.1 ((crosses_iff _ _ _ _).2 ⟨h1, h2⟩)

theorem cross_hB2 : ∀ v ∈ C120, ∀ w ∈ C120, d2 v w = E2 →
    gval (hgt dF v) < gval hB2 → gval hB2 < gval (hgt dF w) → (v, w) ∈ crossB := by
  intro v hv w hw he h1 h2
  exact (edge_facts hv hw he).2.2.2.2 ((crosses_iff _ _ _ _).2 ⟨h1, h2⟩)

/-! ### Layers and listed edges (all `decide +kernel` on whole numbers) -/

/-- corner-first: every corner is the tip (height 8), in the 4-layer (`h4`), in the 12-layer (`hG`), or below `hG`;
the tip is one corner, the 4-layer four, the 12-layer the twelve of `secG`; halfway is `(hG + h4)/2` -/
theorem cF_layers :
    C120.all (fun v => hgt dC v == (8, 0) || hgt dC v == h4 || hgt dC v == hG || glt (hgt dC v) hG) = true ∧
    (C120.filter (fun v => hgt dC v == (8, 0))).length = 1 ∧ (C120.filter (fun v => hgt dC v == h4)).length = 4 ∧
    C120.filter (fun v => hgt dC v == hG) = secG ∧ secG.length = 12 ∧ hG + h4 = gmul (2, 0) hLm ∧
    glt h4 (8, 0) = true ∧ glt hG h4 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide,
    by decide, by decide⟩

/-- the 12 edges of `crossC` are edges of the 120-cell from the 12-layer to the 4-layer, distinct -/
theorem crossC_ok : crossC.all (fun p => C120.elem p.1 && C120.elem p.2 && d2 p.1 p.2 == E2 &&
    hgt dC p.1 == hG && hgt dC p.2 == h4) = true ∧ crossC.length = 12 ∧ crossC.Nodup := by
  refine ⟨by decide +kernel, by decide, by decide +kernel⟩

/-- the 24-corner layer at height `4φ = (φ/2) · 8` -/
theorem icx_layer : C120.filter (fun v => hgt dC v == hI) = secI ∧ secI.length = 24 ∧
    gmul (8, 0) (0, 1) = gmul (2, 0) hI := by
  refine ⟨by decide +kernel, by decide, by decide⟩

/-- cell-first: the layers `x₁ = 2` (30 corners) and `x₁ = √5` (20 corners), with no corner strictly between -/
theorem bF_layers : (C120.filter (fun v => hgt dF v == bLo)).length = 30 ∧
    (C120.filter (fun v => hgt dF v == bHi)).length = 20 ∧
    C120.all (fun v => !(glt bLo (hgt dF v) && glt (hgt dF v) bHi)) = true ∧ glt bLo bHi = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem crossB_ok : crossB.all (fun p => C120.elem p.1 && C120.elem p.2 && d2 p.1 p.2 == E2 &&
    hgt dF p.1 == bLo && hgt dF p.2 == bHi) = true ∧ crossB.length = 60 ∧ crossB.Nodup := by
  refine ⟨by decide +kernel, by decide, by decide +kernel⟩

/-! ### The cut Platonic solids (targets), in `ℤ[φ]³` (fourth coordinate 0) -/

def q0 : Q8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- the pairs `i < j` of corners at squared distance `m` (the edges, when `m` is the least distance) -/
def edgesOf (V : List Q8) (m : G) : List (ℕ × ℕ) :=
  (List.range V.length).flatMap fun i => (List.range V.length).filterMap fun j =>
    if i < j ∧ d2 (V.getD i q0) (V.getD j q0) = m then some (i, j) else none

/-- the corners of the solid `s · V` cut at `x / s` of each edge: two points per edge -/
def cutPts (V : List Q8) (E : List (ℕ × ℕ)) (x : G) (s : ℤ) : List Q8 :=
  E.flatMap fun e =>
    [add8 (smul8 (s, 0) (V.getD e.1 q0)) (smul8 x (sub8 (V.getD e.2 q0) (V.getD e.1 q0))),
      add8 (smul8 (s, 0) (V.getD e.2 q0)) (smul8 x (sub8 (V.getD e.1 q0) (V.getD e.2 q0)))]

/-- the regular tetrahedron `(1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1)` (edge² 8) -/
def tet : List Q8 := [⟨1, 0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, -1, 0, -1, 0, 0, 0⟩, ⟨-1, 0, 1, 0, -1, 0, 0, 0⟩,
  ⟨-1, 0, -1, 0, 1, 0, 0, 0⟩]

/-- the regular octahedron `±eᵢ` (edge² 2) -/
def oct : List Q8 := [⟨1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, -1, 0, 0, 0⟩]

/-- the regular dodecahedron `(±1, ±1, ±1)`, `(0, ±1/φ, ±φ)` and cyclic (edge² `(2/φ)² = 8 − 4φ`) -/
def dod : List Q8 :=
  [⟨1, 0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, -1, 0, 0, 0⟩, ⟨1, 0, -1, 0, 1, 0, 0, 0⟩, ⟨1, 0, -1, 0, -1, 0, 0, 0⟩,
    ⟨-1, 0, 1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, 1, 0, -1, 0, 0, 0⟩, ⟨-1, 0, -1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, -1, 0, -1, 0, 0, 0⟩,
    ⟨0, 0, -1, 1, 0, 1, 0, 0⟩, ⟨-1, 1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 1, 0, 0⟩,
    ⟨0, 0, -1, 1, 0, -1, 0, 0⟩, ⟨-1, 1, 0, -1, 0, 0, 0, 0⟩, ⟨0, -1, 0, 0, -1, 1, 0, 0⟩,
    ⟨0, 0, 1, -1, 0, 1, 0, 0⟩, ⟨1, -1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 1, -1, 0, 0⟩,
    ⟨0, 0, 1, -1, 0, -1, 0, 0⟩, ⟨1, -1, 0, -1, 0, 0, 0, 0⟩, ⟨0, -1, 0, 0, 1, -1, 0, 0⟩]

/-- the three solids: corners distinct, every pair at least an edge apart, and each corner on 3, 4, 3 edges -/
theorem solids_ok :
    (tet.Nodup ∧ (edgesOf tet (8, 0)).length = 6) ∧ (oct.Nodup ∧ (edgesOf oct (2, 0)).length = 12) ∧
    (dod.Nodup ∧ (edgesOf dod (8, -4)).length = 30) ∧
    ((List.range 6).all fun i => (List.range 6).all fun j => i == j ||
      (oct.getD i q0 == oct.getD j q0 |> not) && !glt (d2 (oct.getD i q0) (oct.getD j q0)) (2, 0)) = true ∧
    ((List.range 20).all fun i => (List.range 20).all fun j => i == j ||
      !glt (d2 (dod.getD i q0) (dod.getD j q0)) (8, -4)) = true := by
  refine ⟨⟨by decide, by decide +kernel⟩, ⟨by decide, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

/-- Greater Golden Cut Tetrahedron: the tetrahedron cut at `x = 1/φ² = 2 − φ` -/
def tgtGGCT' : List Q8 := cutPts tet (edgesOf tet (8, 0)) (2, -1) 1
/-- Lesser Golden Cut Tetrahedron, scaled by 5: cut at `x = (3 − φ)/5 = 1/(φ + 2)` -/
def tgtLGCT' : List Q8 := cutPts tet (edgesOf tet (8, 0)) (3, -1) 5
/-- Greater Golden Cut Dodecahedron, scaled by 3: cut at `x = 1/3` -/
def tgtGGCD' : List Q8 := cutPts dod (edgesOf dod (8, -4)) (1, 0) 3
/-- Lesser Golden Cut Dodecahedron, scaled by 11: cut at `x = (4 − φ)/11 = 1/(φ + 3) = (7 − √5)/22` -/
def tgtLGCD' : List Q8 := cutPts dod (edgesOf dod (8, -4)) (4, -1) 11
/-- Greater Golden Cut Octahedron: cut at `x = 1/φ²` -/
def tgtGGCO' : List Q8 := cutPts oct (edgesOf oct (2, 0)) (2, -1) 1

/-- the generated target lists are these cut solids -/
theorem targets_eq : tgtGGCT = tgtGGCT' ∧ tgtLGCT = tgtLGCT' ∧ tgtGGCD = tgtGGCD' ∧ tgtLGCD = tgtLGCD' ∧
    tgtGGCO = tgtGGCO' := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- the cut depths are the golden ones of the paper's Section 2: `xG(3) = φ/(1 + 2φ) = 2 − φ`,
`xL(3) = 1/(φ + 2) = (3 − φ)/5`, `xG(5) = φ/(φ + 2φ) = 1/3`, `xL(5) = 1/(φ² + 2) = (4 − φ)/11` (as products) -/
theorem depths_golden : gmul (2, -1) (1, 2) = (0, 1) ∧ gmul (3, -1) (2, 1) = (5, 0) ∧ gmul (4, -1) (3, 1) = (11, 0) :=
  ⟨by decide, by decide, by decide⟩

/-! ### Matchings -/

/-- `f` is a bijection of `{0, …, n − 1}` -/
def permOK (f : List ℕ) (n : ℕ) : Bool := f.length == n && decide f.Nodup && f.all (· < n)

/-- `k |T_f(i) − T_f(j)|² = m |S_i − S_j|²` for all `i, j`, with `f` a bijection -/
def matchOK (S T : List Q8) (f : List ℕ) (k m : G) : Bool :=
  S.length == T.length && permOK f S.length &&
    (List.range S.length).all fun i => (List.range S.length).all fun j =>
      gmul k (d2 (T.getD (f.getD i 0) q0) (T.getD (f.getD j 0) q0)) == gmul m (d2 (S.getD i q0) (S.getD j q0))

/-- the real meaning of `matchOK` -/
theorem matchOK_real {S T : List Q8} {f : List ℕ} {k m : G} (h : matchOK S T f k m = true) :
    ∀ i < S.length, ∀ j < S.length,
      gval k * ∑ c, (vec (T.getD (f.getD i 0) q0) c - vec (T.getD (f.getD j 0) q0) c) ^ 2 =
        gval m * ∑ c, (vec (S.getD i q0) c - vec (S.getD j q0) c) ^ 2 := by
  intro i hi j hj
  simp only [matchOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := congrArg gval (h.2 i hi j hj)
  rw [gval_mul, gval_mul] at this
  rw [rd2_vec, rd2_vec]; exact this

/-- (c) Greater: the 12 corners of the layer and the Greater Golden Cut Tetrahedron, factor `4 − 2φ` -/
theorem cG_match : matchOK secG tgtGGCT fG (1, 0) (4, -2) = true := by decide +kernel

/-- (c) Lesser: the 12 midpoints (doubled) of the crossing edges and the Lesser Golden Cut Tetrahedron (scaled 5),
factor 10; the midpoints lie at height `hLm` -/
def secL : List Q8 := crossC.map fun p => add8 p.1 p.2
theorem cL_height : secL.all (fun v => hgt dC v == gmul (2, 0) hLm) = true := by decide +kernel
theorem cL_match : matchOK secL tgtLGCT fL (1, 0) (10, 0) = true := by decide +kernel

/-- Icosaxes: the 24 corners at height `4φ`, the octahedron cut at `1/φ²` (`2 d2T = (2 − φ) d2S`) and Icosaxes v7
doubled (`2 d2T = (1 + φ) d2S`) -/
theorem icx_match_oct : matchOK secI tgtGGCO fI (2, 0) (2, -1) = true := by decide +kernel
theorem icx_match_v7 : matchOK secI tgtICX fX (2, 0) (1, 1) = true := by decide +kernel

/-- the factor for Icosaxes v7 (undoubled: squared distances `/4`) against the section of the 120-cell of
circumradius² 8 is `φ²/8`; for the atlas of #65 (circumradius² `φ⁴/2`) it is `(φ²/8) · 8/(φ⁴/2) = 3 − √5` -/
theorem icx_factor_atlas :
    (Real.goldenRatio ^ 2 / 8) * (8 / (Real.goldenRatio ^ 4 / 2)) = 3 - √5 := by
  have h5 : √5 = 2 * Real.goldenRatio - 1 := by unfold Real.goldenRatio; ring
  rw [h5]
  generalize hg : Real.goldenRatio = g
  have h : g ^ 2 = g + 1 := hg ▸ Real.goldenRatio_sq
  have hp : 0 < g := hg ▸ Real.goldenRatio_pos
  have hg4 : g ^ 4 = 3 * g + 2 := by nlinarith [h]
  rw [hg4]
  have : (3 * g + 2) ≠ 0 := by positivity
  field_simp
  grind

/-- (b): the 60 crossing points at `t = 1/φ²` and `t = 1/φ` of the gap, their heights, and the matches with the
Greater (scaled 3, factor `2 + 3φ`) and Lesser (scaled 11, factor `29 + 45φ`) Golden Cut Dodecahedra -/
def secB1 : List Q8 := crossB.map fun p => add8 p.1 (smul8 tG (sub8 p.2 p.1))
def secB2 : List Q8 := crossB.map fun p => add8 p.1 (smul8 tL (sub8 p.2 p.1))
theorem bB_heights : secB1.all (fun v => hgt dF v == hB1) = true ∧ secB2.all (fun v => hgt dF v == hB2) = true ∧
    gmul tG (1, 1) = (1, 0) ∧ gmul tL (0, 1) = (1, 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide⟩
theorem bG_match : matchOK secB1 tgtGGCD fB1 (1, 0) (2, 3) = true := by decide +kernel
theorem bL_match : matchOK secB2 tgtLGCD fB2 (1, 0) (29, 45) = true := by decide +kernel

/-! ### Controls: perturbed statements fail -/

/-- the 12-layer does not match the Lesser cut, nor the midpoints the Greater -/
theorem cG_control : matchOK secG tgtLGCT fG (1, 0) (10, 0) = false := by decide +kernel
theorem cL_control : matchOK secL tgtGGCT fL (1, 0) (4, -2) = false := by decide +kernel
/-- the Greater dodecahedron is not at `t = 1/φ`, and a wrong factor fails -/
theorem bG_control : matchOK secB2 tgtGGCD fB1 (1, 0) (2, 3) = false := by decide +kernel
theorem bL_control : matchOK secB2 tgtLGCD fB2 (1, 0) (29, 44) = false := by decide +kernel
theorem icx_control : matchOK secI tgtICX fX (2, 0) (2, -1) = false := by decide +kernel
/-- an edge does cross a height strictly inside the 4-to-12 gap: the halfway height is crossed (by `crossC`) -/
theorem cross_control : crosses dC hLm (crossC.getD 0 (q0, q0)).1 (crossC.getD 0 (q0, q0)).2 = true := by
  decide +kernel

end Rec079
