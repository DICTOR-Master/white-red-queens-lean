module

public import Queens.Bridge

@[expose] public section

/-!
# The White Queen and the Red Queen: the statements of `Challenge.lean`, proved

Each theorem here has the statement of the theorem of the same name (without the prime) in `Challenge.lean`.
-/

namespace Queens.Proof

open Finset Rec079 Rec040

local notation "φ" => Real.goldenRatio

theorem whiteQueen_card' : whiteQueen.card = 120 ∧ ∀ x ∈ whiteQueen, inner4 x x = 1 := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [whiteQueen_eq, card_toFinset_map W_nodup fun x _ y _ h => cornerR_inj h]; exact wq_corners.1
  · obtain ⟨w, hw, rfl⟩ := mem_whiteQueen.1 hx
    have h := List.all_eq_true.1 wq_corners.2.2 w hw
    simp only [beq_iff_eq] at h
    have e : inner4 (cornerR w) (cornerR w) = (φ ^ 2 / 2) ^ 2 * gval (dot8 w w) := by
      simp only [inner4, cornerR, vecM, Pi.smul_apply, smul_eq_mul]
      rw [← rdot_vec, Finset.mul_sum, ← sum_τ (fun i => (φ ^ 2 / 2) ^ 2 * (vec w i * vec w i))]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h, const_norm]

theorem whiteQueen_dist_ge' : ∀ x ∈ whiteQueen, ∀ y ∈ whiteQueen, x ≠ y → (1 / φ) ^ 2 ≤ sqDist x y := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := mem_whiteQueen.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_whiteQueen.1 hy
  have h := List.all_eq_true.1 (List.all_eq_true.1 wq_edge_min u hu) v hv
  have hne : (u == v) = false := by simpa using fun e : u = v => hxy (e ▸ rfl)
  simp only [hne, Bool.false_or, Bool.not_eq_true'] at h
  have hle : gval wE2 ≤ gval (d2 u v) := by
    by_contra hc; push_neg at hc; rw [(glt_iff _ _).2 hc] at h; exact absurd h (by decide)
  rw [sqDist_cornerR, ← const_wE2]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem whiteCells_card' : whiteCells.card = 600 := by
  rw [whiteCells_eq, card_toFinset_map C120_nodup' cellR_inj]; exact C120_length

theorem redQueen_card' : redQueen.card = 600 := by
  rw [redQueen_eq, card_toFinset_map C120_nodup' fun x _ y _ h => centreR_inj h]; exact C120_length

theorem redQueen_dist_ge' : ∀ x ∈ redQueen, ∀ y ∈ redQueen, x ≠ y → (1 / 4) ^ 2 ≤ sqDist x y := by
  intro x hx y hy hxy
  rw [redQueen_eq] at hx hy
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  rw [sqDist_centreR, ← const_E2]
  exact mul_le_mul_of_nonneg_left (edge_min u hu v hv fun e => hxy (e ▸ rfl)) (by positivity)

theorem redQueen_edges' : redQueenGraph.edgeFinset.card = 1200 := by
  rw [← isoRed.card_edgeFinset_eq]; exact rq_edges

theorem redFaces_card' : redFaces.card = 720 := by
  rw [redFaces, Finset.card_image_of_injOn, ← isoWhite.card_edgeFinset_eq, wq_edges]
  intro e1 he1 e2 he2 h
  obtain ⟨u, hu, v, hv, huv, x, y, hx, hy, rfl⟩ := edge_rep he1
  obtain ⟨u', hu', v', hv', huv', x', y', hx', hy', rfl⟩ := edge_rep he2
  rw [redFace_eq hu hv hx hy, redFace_eq hu' hv' hx' hy'] at h
  have hP := filter_eq_of_image h
  obtain ⟨h1, h2⟩ := rq_pentagon_inj hu hv huv hu' hv' huv' hP
  have ex : ∀ {a : whiteQueen} {s t : Q8}, (a : R4) = cornerR s → s = t → (a : R4) = cornerR t :=
    fun h e => e ▸ h
  rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
  · exact absurd (e1.trans e2.symm) (W_ne_of_edge huv')
  · rw [Subtype.ext (hx'.trans (by rw [e1, ← hx])), Subtype.ext (hy'.trans (by rw [e2, ← hy]))]
  · rw [Subtype.ext (hx'.trans (by rw [e1, ← hy])), Subtype.ext (hy'.trans (by rw [e2, ← hx]))]
    exact Sym2.eq_swap
  · exact absurd (e1.trans e2.symm) (W_ne_of_edge huv')

theorem redFace_pentagon' : ∀ P ∈ redFaces, IsRegularPentagon P (1 / 4) := by
  intro P hP
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := face_rep hP
  obtain ⟨-, ⟨g, hg⟩, -⟩ := rq_pentagon hu hv huv
  exact pentagon_regular (C120_nodup'.filter _) hg

theorem redFace_two_cells' : ∀ P ∈ redFaces, (whiteQueen.filter fun w => P ⊆ redCell w).card = 2 := by
  intro P hP
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := face_rep hP
  have key := (rq_pentagon hu hv huv).2.2
  have : whiteQueen.filter (fun w => ((rqPent u v).map centreR).toFinset ⊆ redCell w) =
      {cornerR u, cornerR v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hsub⟩
      obtain ⟨t, ht, rfl⟩ := mem_whiteQueen.1 hx
      rw [redCell_eq ht, subset_map_centreR, key t ht] at hsub
      rcases hsub with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨mem_whiteQueen.2 ⟨u, hu, rfl⟩, by rw [redCell_eq hu, subset_map_centreR, key u hu]; exact Or.inl rfl⟩
      · exact ⟨mem_whiteQueen.2 ⟨v, hv, rfl⟩, by rw [redCell_eq hv, subset_map_centreR, key v hv]; exact Or.inr rfl⟩
  rw [this, Finset.card_pair fun h => W_ne_of_edge huv (cornerR_inj h)]

theorem redCells_card' : (whiteQueen.image redCell).card = 120 := by
  rw [whiteQueen_eq, image_toFinset_map, card_toFinset_map W_nodup, wq_corners.1]
  intro w hw v hv h
  simp only [redCell_eq hw, redCell_eq hv] at h
  exact rq_cell_inj hw hv (filter_eq_of_image h)

theorem redCell_dodecahedron' : ∀ w ∈ whiteQueen,
    (redCell w).card = 20 ∧ IsSimilarTo (redCell w) dodecahedron (φ / 8) ∧
      centroid (redCell w) = ((2 + 3 * φ) / 8) • w := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_whiteQueen.1 hx
  obtain ⟨hlen, ⟨f, hf⟩, hsum, -⟩ := rq_cell ht
  have hT : (rqCell t).Nodup := C120_nodup'.filter _
  have hcard : (redCell (cornerR t)).card = 20 := by
    rw [redCell_eq ht, card_toFinset_map hT fun x _ y _ h => centreR_inj h, hlen]
  refine ⟨hcard, by rw [redCell_eq ht]; exact dodecahedron_similar hT hf, ?_⟩
  rw [centroid, hcard, redCell_eq ht, List.sum_toFinset _ (List.Nodup.map_on (fun x _ y _ h => centreR_inj h) hT),
    List.map_id', show centreR = fun q => (φ ^ 2 / 8) • vecM q from rfl, sum_map_smul_vec, hsum, vecM_smul,
    smul_smul, cornerR, smul_smul]
  rw [smul_smul]
  exact congrArg (· • vecM t) (by simp only [gval]; push_cast; ring)

/-! ### Layers -/

/-- The first coordinates of the 600 normals, in the order of their heights, descending. -/
def levRQ : List G := [(1, 1), (-1, 2), (2, 0), (0, 1), (1, 0), (-1, 1), (2, -1), (0, 0), (-2, 1), (1, -1), (-1, 0),
  (0, -1), (-2, 0), (1, -2), (-1, -1)]

/-- The first coordinates of the 120 corners of `W`, descending. -/
def levWQ : List G := [(4, -2), (-1, 1), (2, -1), (-3, 2), (0, 0), (3, -2), (-2, 1), (1, -1), (-4, 2)]

theorem levRQ_all : C120.all (fun n => levRQ.elem (n.a0, n.b0)) = true := by decide +kernel
theorem levRQ_count : ∀ i : Fin 15, (C120.filter fun n => (n.a0, n.b0) == levRQ.getD i 0).length =
    ![20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20] i := by decide +kernel
theorem levRQ_anti : ∀ i j : Fin 15, i < j → glt (levRQ.getD j 0) (levRQ.getD i 0) = true := by decide +kernel
theorem levWQ_all : W.all (fun n => levWQ.elem (n.a0, n.b0)) = true := by decide +kernel
theorem levWQ_count : ∀ i : Fin 9, (W.filter fun n => (n.a0, n.b0) == levWQ.getD i 0).length =
    ![1, 12, 20, 12, 30, 12, 20, 12, 1] i := by decide +kernel
theorem levWQ_anti : ∀ i j : Fin 9, i < j → glt (levWQ.getD j 0) (levWQ.getD i 0) = true := by decide +kernel

lemma corner0_mem : corner0 ∈ whiteQueen := by
  have h : toQ8τ zA ∈ W := by decide +kernel
  refine mem_whiteQueen.2 ⟨_, h, ?_⟩
  rw [cornerR_toQ8, ← zA_R]; rfl

lemma inner_corner0 (k : ℝ) (q : Q8) : inner4 (k • vecM q) corner0 = k * gval (q.a0, q.b0) := by
  have h0 : τ 0 = 0 := by decide
  simp [inner4, Fin.sum_univ_four, corner0, vecM, h0, vec, Q8.c]

/-- Layers of the image of a list along `corner0`, from the counts of first coordinates. -/
lemma layers {m : ℕ} {L : List Q8} (hL : L.Nodup) {k : ℝ} (hk : 0 < k) (lev : List G) (cnt : Fin m → ℕ)
    (hall : L.all (fun n => lev.elem (n.a0, n.b0)) = true)
    (hcount : ∀ i : Fin m, (L.filter fun n => (n.a0, n.b0) == lev.getD i 0).length = cnt i)
    (hanti : ∀ i j : Fin m, i < j → glt (lev.getD j 0) (lev.getD i 0) = true) (hlen : lev.length = m) :
    ∃ h : Fin m → ℝ, StrictAnti h ∧ (∀ x ∈ (L.map fun q => k • vecM q).toFinset, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, ((L.map fun q => k • vecM q).toFinset.filter fun x => inner4 x corner0 = h i).card = cnt i := by
  have hinj : ∀ x ∈ L, ∀ y ∈ L, k • vecM x = k • vecM y → x = y := fun x _ y _ h => smul_vec_inj hk.ne' h
  refine ⟨fun i => k * gval (lev.getD i 0), fun i j hij => ?_, fun x hx => ?_, fun i => ?_⟩
  · exact mul_lt_mul_of_pos_left ((glt_iff _ _).1 (hanti i j hij)) hk
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    have h := List.all_eq_true.1 hall n hn
    rw [List.elem_iff] at h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [inner_corner0]; simp only [List.getD_eq_getElem _ _ (by omega : i < lev.length), he]
  · rw [card_filter_map hL hinj, ← hcount i]
    congr 1; apply List.filter_congr; intro n _
    rw [inner_corner0, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    constructor
    · intro h; exact gval_inj (mul_left_cancel₀ hk.ne' h)
    · intro h; rw [h]

theorem redQueen_layers' : corner0 ∈ whiteQueen ∧
    ∃ h : Fin 15 → ℝ, StrictAnti h ∧ (∀ x ∈ redQueen, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, (redQueen.filter fun x => inner4 x corner0 = h i).card =
        ![20, 20, 30, 60, 60, 60, 20, 60, 20, 60, 60, 60, 30, 20, 20] i := by
  refine ⟨corner0_mem, ?_⟩
  rw [redQueen_eq]
  exact layers C120_nodup' (by have := phi_ne; positivity) levRQ _ levRQ_all levRQ_count levRQ_anti (by decide)

theorem whiteQueen_layers' : corner0 ∈ whiteQueen ∧
    ∃ h : Fin 9 → ℝ, StrictAnti h ∧ (∀ x ∈ whiteQueen, ∃ i, inner4 x corner0 = h i) ∧
      ∀ i, (whiteQueen.filter fun x => inner4 x corner0 = h i).card = ![1, 12, 20, 12, 30, 12, 20, 12, 1] i := by
  refine ⟨corner0_mem, ?_⟩
  rw [whiteQueen_eq]
  exact layers W_nodup (by have := phi_ne; positivity) levWQ _ levWQ_all levWQ_count levWQ_anti (by decide)

end Queens.Proof
