module

public import Queens.Rec040.Scan0
public import Queens.Chunks
public import Queens.Rec040.Scan1
public import Queens.Rec040.Scan2
public import Queens.Rec040.Scan3
public import Queens.Rec040.Scan4
public import Queens.Rec040.Scan5
public import Queens.Rec040.Scan6
public import Queens.Rec040.Scan7
public import Queens.Rec040.Scan8
public import Queens.Rec040.Scan9
public import Queens.Rec040.Round0
public import Queens.Rec040.Round1
public import Queens.Rec040.Round2
public import Queens.Rec040.Round3
public import Queens.Rec040.Round4
public import Queens.Rec040.Round5
public import Queens.Rec040.Round6
public import Queens.Rec040.Round7
public import Queens.Rec040.MeaningRound

@[expose] public section

/-!
# Record 040 (paper #65, "The Red Queen 120-cell"), §2: the Red Queen built from the White Queen, counts and layers

* `rq_corners`: every one of the 600 corners `n` of the 120-cell is (four times) the centre of a cell of the 600-cell:
  exactly four of her 120 corners lie on the hyperplane `⟪n, ·⟫ = 1`, all others on one side, pairwise one edge
  apart, summing to `n`. The 600 corners are distinct (`C120_nodup'`).
* `rq_edge_iff`, `rq_degree`, `rq_edges`: two corners are one edge (`E2`, the least distance, Rec079 `edge_min`)
  apart exactly when their cells share a triangle; four edges at every corner; 1200 edges.
* `wq_edges`, `rq_pentagon`, `rq_pentagon_inj`: the White Queen has 720 edges; round each, exactly five of her cells,
  a regular pentagon lying in exactly two cells of the Red Queen; distinct edges give distinct pentagons (720).
* `rq_cell`, `rq_cell_inj`: round each of her 120 corners, her twenty cells form a regular dodecahedron with its
  centre on the axis of that corner; distinct corners give distinct cells (120).
* `rq_corner_layers`, `rq_cell_layers`: the 600 corners stand in fifteen layers 20, 20, 30, 60, 60, 60, 20, 60, 20,
  60, 60, 60, 30, 20, 20 along the axis of one cell (the heights of the White Queen's cell centres along one of her
  corners: her Cleo shells, #63), and the 120 cells in nine layers 1, 12, 20, 12, 30, 12, 20, 12, 1 round one cell.

With Claude (Anthropic).
-/

namespace Rec040

open Rec079 Finset

/-! ### Assembling the chunks -/

lemma zip_split : C120.zip tabF = L8_0.zip tabF0 ++ L8_1.zip tabF1 ++ L8_2.zip tabF2 ++ L8_3.zip tabF3 ++
    L8_4.zip tabF4 ++ L8_5.zip tabF5 ++ L8_6.zip tabF6 ++ L8_7.zip tabF7 ++ L8_8.zip tabF8 ++ L8_9.zip tabF9 := by
  have e : ∀ {α β : Type} (a b : List α) (c d : List β), a.length = c.length →
      (a ++ b).zip (c ++ d) = a.zip c ++ b.zip d := fun a b c d h => List.zip_append h
  simp only [C120, tabF]
  repeat rw [e _ _ _ _ (by decide +kernel)]

theorem rows : ∀ p ∈ C120.zip tabF, rowOK p.1 p.2 = true := by
  have h : (C120.zip tabF).all (fun p => rowOK p.1 p.2) = true := by
    rw [zip_split]
    simp only [List.all_append, scan0, scan1, scan2, scan3, scan4, scan5, scan6, scan7, scan8, scan9,
      Bool.and_self]
  exact fun p hp => List.all_eq_true.1 h p hp

lemma all_of_chunks {α : Type*} (L : List α) (p : α → Bool) (hL : L.length ≤ 120)
    (h : ∀ k < 8, ((L.drop (15 * k)).take 15).all p = true) : ∀ x ∈ L, p x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hk : i / 15 < 8 := by omega
  have hc := h _ hk
  have hj : i % 15 < ((L.drop (15 * (i / 15))).take 15).length := by
    simp only [List.length_take, List.length_drop]; omega
  have := List.all_eq_true.1 hc _ (List.getElem_mem hj)
  simp only [List.getElem_take, List.getElem_drop] at this
  have e : 15 * (i / 15) + i % 15 = i := Nat.div_add_mod i 15
  simp only [e] at this; exact this

theorem rounds : ∀ x ∈ R, roundP x = true := by
  apply all_of_chunks R roundP (by simp only [R, List.length_zip]; decide +kernel)
  intro k hk
  interval_cases k
  exacts [round0, round1, round2, round3, round4, round5, round6, round7]

/-! ### The White Queen -/

/-- The 120 corners of the White Queen are distinct and on one sphere. -/
theorem wq_corners : W.length = 120 ∧ W.Nodup ∧ W.all (fun w => dot8 w w == (20, -12)) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 10000000 in
/-- No two corners of the White Queen are closer than her edge `wE2`. -/
theorem wq_edge_min : W.all (fun w => W.all fun u => w == u || !glt (d2 w u) wE2) = true := by
  apply Queens.Chunks.all_of_rows _ _ 120 (by decide +kernel)
  intro j hj; interval_cases j <;> decide +kernel

/-! ### Statements -/

/-- **§2: the corners of the Red Queen are the cell centres of the White Queen.** -/
theorem rq_corners {n : Q8} (hn : n ∈ C120) :
    (W.filter (onCell n)).length = 4 ∧ sumQ (W.filter (onCell n)) = n ∧
      (∀ a ∈ W.filter (onCell n), ∀ b ∈ W.filter (onCell n), a ≠ b → d2 a b = wE2) ∧
      ∀ w ∈ W, gval (dot8 n w) ≤ 2 := cell_facts rows hn

theorem C120_nodup' : C120.Nodup := C120_nodup rows

/-- **§2: two corners are joined (one edge apart) exactly when their cells share a triangle.** -/
theorem rq_edge_iff {n m : Q8} (hn : n ∈ C120) (hm : m ∈ C120) :
    d2 n m = E2 ↔ n ≠ m ∧ (W.filter (fun w => onCell n w && onCell m w)).length = 3 := edge_iff rows hn hm

/-- **§2: four edges at every corner.** -/
theorem rq_degree {n : Q8} (hn : n ∈ C120) : (C120.filter fun m => d2 n m == E2).length = 4 := degree_four rows hn

/-- The edge graph of the Red Queen on her 600 (distinct) corners. -/
def rqGraph : SimpleGraph (Fin C120.length) where
  Adj i j := d2 C120[i] C120[j] = E2
  symm := ⟨fun i j h => by rw [d2_comm]; exact h⟩
  loopless := ⟨fun i h => by rw [d2_self'] at h; exact absurd h (by decide)⟩

instance : DecidableRel rqGraph.Adj := fun i j => decEq (d2 C120[i] C120[j]) E2

/-- **§2: the Red Queen has 1200 edges.** -/
theorem rq_edges : rqGraph.edgeFinset.card = 1200 := by
  have hs := rqGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, rqGraph.degree v = 4 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have := card_filter_idx C120 (fun m => d2 C120[v] m == E2)
    simp only [Fin.getElem_fin] at this
    rw [rq_degree (List.getElem_mem v.2)] at this
    rw [← this]; congr 1
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, C120_length, smul_eq_mul] at hs
  omega

/-- The edge graph of the White Queen on her 120 corners. -/
def wqGraph : SimpleGraph (Fin W.length) where
  Adj i j := d2 W[i] W[j] = wE2
  symm := ⟨fun i j h => by rw [d2_comm]; exact h⟩
  loopless := ⟨fun i h => by rw [d2_self'] at h; exact absurd h (by decide)⟩

instance : DecidableRel wqGraph.Adj := fun i j => decEq (d2 W[i] W[j]) wE2

/-- **The White Queen has 720 edges**, twelve at every corner. -/
theorem wq_edges : wqGraph.edgeFinset.card = 720 := by
  have hs := wqGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, wqGraph.degree v = 12 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have := card_filter_idx W (fun m => d2 W[v] m == wE2)
    simp only [Fin.getElem_fin] at this
    rw [wq_degree rounds (List.getElem_mem v.2)] at this
    rw [← this]; congr 1
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, wq_corners.1, smul_eq_mul] at hs
  omega

/-- **§2: the pentagons.** Round every edge `w w'` of the White Queen, five of her cells: a regular pentagon lying in
exactly the two cells `rqCell w`, `rqCell w'` of the Red Queen. -/
theorem rq_pentagon {w w' : Q8} (hw : w ∈ W) (hw' : w' ∈ W) (he : d2 w w' = wE2) :
    (rqPent w w').length = 5 ∧ (∃ g, matchOK pent (rqPent w w') g (1, 0) (2, -1) = true) ∧
      ∀ u ∈ W, (∀ n ∈ rqPent w w', n ∈ rqCell u) ↔ (u = w ∨ u = w') := by
  obtain ⟨h1, h2, h3⟩ := pentagon rounds hw hw' he
  refine ⟨h1, h2, fun u hu => ?_⟩
  rw [← h3 u hu]
  constructor
  · intro h n hn; exact (List.mem_filter.1 (h n hn)).2
  · intro h n hn
    exact List.mem_filter.2 ⟨(List.mem_filter.1 hn).1, h n hn⟩

/-- **§2: 720 pentagons**: distinct edges give distinct pentagons. -/
theorem rq_pentagon_inj {w w' v v' : Q8} (hw : w ∈ W) (hw' : w' ∈ W) (he : d2 w w' = wE2) (hv : v ∈ W)
    (hv' : v' ∈ W) (hf : d2 v v' = wE2) (hP : rqPent w w' = rqPent v v') :
    (v = w ∨ v = w') ∧ (v' = w ∨ v' = w') := pentagon_inj rounds hw hw' he hv hv' hf hP

/-- **§2: the 120 cells are regular dodecahedra**, each with its centre on the axis of its corner of the White
Queen. -/
theorem rq_cell {w : Q8} (hw : w ∈ W) :
    (rqCell w).length = 20 ∧ (∃ f, matchOK dod (rqCell w) f (1, 0) (2, -1) = true) ∧
      sumQ (rqCell w) = smul8 (20, 30) w ∧ ∀ u ∈ W, (∀ n ∈ rqCell w, onCell n u = true) → u = w :=
  cell_dodecahedron rounds hw

/-- **§2: 120 cells**: distinct corners of the White Queen give distinct cells. -/
theorem rq_cell_inj {w v : Q8} (hw : w ∈ W) (hv : v ∈ W) (h : rqCell w = rqCell v) : w = v :=
  cell_inj rounds hw hv h

/-! ### Layers -/

/-- the first corner of the White Queen -/
def w0 : Q8 := ⟨-4, 2, 0, 0, 0, 0, 0, 0⟩

lemma w0_mem : w0 ∈ W := by decide +kernel

/-- **§2 Layers: the 600 corners in fifteen layers** along the axis `w0` (the axis of the cell `rqCell w0`, whose 20
corners form the first layer): heights `dot8 n w0` take exactly the fifteen values `levC`, strictly decreasing,
with these counts. Since `n` is four times the centre of the White Queen's cell `n` and `w0` is twice her corner,
these are her cells grouped by the height of their centres along one corner: the Cleo shells of #63. -/
theorem rq_corner_layers :
    levC.map (fun h => (C120.filter fun n => dot8 n w0 == h).length) =
        [20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20] ∧
      C120.all (fun n => levC.elem (dot8 n w0)) = true ∧ (levC.zip levC.tail).all (fun p => glt p.2 p.1) = true ∧
      (C120.filter fun n => dot8 n w0 == (2, 0)) = rqCell w0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

/-- **§2 Layers: the 120 cells in nine layers** round the cell `rqCell w0`: the centre of `rqCell w` is on the axis of
`w` (`rq_cell`), and the heights `dot8 w w0` take exactly the nine values `levW`, strictly decreasing, with these
counts. -/
theorem rq_cell_layers :
    levW.map (fun h => (W.filter fun w => dot8 w w0 == h).length) = [1, 12, 20, 12, 30, 12, 20, 12, 1] ∧
      W.all (fun w => levW.elem (dot8 w w0)) = true ∧ (levW.zip levW.tail).all (fun p => glt p.2 p.1) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Rec040
