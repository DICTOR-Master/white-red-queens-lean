module

public import Queens.BridgeW
public import Queens.Rec040.Main
public import Queens.Clique7

@[expose] public section

/-!
# The White Queen and the Red Queen: the statements, proved from the exact checks

With the readable White Queen identified with the exact list `W` (`whiteQueen_eq`), every statement of `Challenge.lean`
is carried over from record 040 (`Rec040.Main`), record 079 (`edge_min`) and the new clique check (`Clique*`):
* her cells are exactly the 600 sets `cellR n`, `n ∈ C120` (`whiteCells_eq`), whose centres are the points `centreR n`
  (`centroid_cellR`), so the Red Queen is the image of `C120` (`redQueen_eq`);
* the edge graphs are isomorphic to those of record 040 (`isoRed`, `isoWhite`);
* faces and cells of the Red Queen are the images of `rqPent` and `rqCell` (`redFace_eq`, `redCell_eq`).
-/

namespace Queens.Proof

open Finset Rec079 Rec040

local notation "φ" => Real.goldenRatio

/-! ### Lists and their images -/

lemma W_nodup : W.Nodup := wq_corners.2.1

lemma vecM_sumQ (L : List Q8) : vecM (sumQ L) = (L.map vecM).sum := by
  funext i; simp only [vecM]; rw [vec_sumQ]
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, vecM]

lemma sqDist_comm {n : ℕ} (x y : Fin n → ℝ) : sqDist x y = sqDist y x := by
  simp only [sqDist]; exact Finset.sum_congr rfl fun i _ => by ring

lemma sqDist_cornerR (p q : Q8) : sqDist (cornerR p) (cornerR q) = (φ ^ 2 / 2) ^ 2 * gval (d2 p q) :=
  sqDist_smul_vec _ p q

lemma sqDist_centreR (p q : Q8) : sqDist (centreR p) (centreR q) = (φ ^ 2 / 8) ^ 2 * gval (d2 p q) :=
  sqDist_smul_vec _ p q


lemma card_toFinset_map {α β : Type*} [DecidableEq β] {L : List α} {f : α → β} (hL : L.Nodup)
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).toFinset.card = L.length := by
  rw [List.toFinset_card_of_nodup (List.Nodup.map_on hf hL), List.length_map]

lemma card_filter_map {α β : Type*} [DecidableEq β] {L : List α} {f : α → β} (hL : L.Nodup)
    (hf : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) (q : β → Prop) [DecidablePred q] :
    ((L.map f).toFinset.filter q).card = (L.filter fun a => decide (q (f a))).length := by
  have : (L.map f).toFinset.filter q = ((L.filter fun a => decide (q (f a))).map f).toFinset := by
    ext y; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hq⟩; exact ⟨a, ⟨ha, hq⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hq⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hq⟩
  rw [this, card_toFinset_map (hL.filter _) fun x hx y hy h =>
    hf x (List.mem_of_mem_filter hx) y (List.mem_of_mem_filter hy) h]

lemma image_toFinset_map {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (L : List α) (f : α → β) (g : β → γ) :
    (L.map f).toFinset.image g = (L.map fun a => g (f a)).toFinset := by
  ext z; simp

lemma mem_whiteQueen {x : R4} : x ∈ whiteQueen ↔ ∃ w ∈ W, cornerR w = x := by
  rw [whiteQueen_eq]; simp

lemma mem_map_centreR {L : List Q8} {n : Q8} : centreR n ∈ (L.map centreR).toFinset ↔ n ∈ L := by
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨m, hm, he⟩ => centreR_inj he ▸ hm, fun h => ⟨n, h, rfl⟩⟩

lemma subset_map_centreR {L M : List Q8} :
    (L.map centreR).toFinset ⊆ (M.map centreR).toFinset ↔ ∀ n ∈ L, n ∈ M := by
  constructor
  · intro h n hn; exact mem_map_centreR.1 (h (mem_map_centreR.2 hn))
  · intro h x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact mem_map_centreR.2 (h n hn)

/-- Two filters of `C120` with the same image are equal. -/
lemma filter_eq_of_image {p q : Q8 → Bool}
    (h : ((C120.filter p).map centreR).toFinset = ((C120.filter q).map centreR).toFinset) :
    C120.filter p = C120.filter q := by
  apply List.filter_congr; intro n hn
  have h1 := mem_map_centreR (L := C120.filter p) (n := n)
  have h2 := mem_map_centreR (L := C120.filter q) (n := n)
  rw [h, h2] at h1
  simp only [List.mem_filter, hn, true_and] at h1
  exact Bool.eq_iff_iff.2 h1.symm

/-! ### The cells of the White Queen -/

/-- The cell of the White Queen with normal `n`: her corners on the hyperplane of `n`. -/
noncomputable def cellR (n : Q8) : Finset R4 := ((W.filter (onCell n)).map cornerR).toFinset

lemma mem_cellR {n w : Q8} (hw : w ∈ W) : cornerR w ∈ cellR n ↔ onCell n w = true := by
  simp only [cellR, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, ⟨-, hon⟩, he⟩; rw [cornerR_inj he] at hon; exact hon
  · intro h; exact ⟨w, ⟨hw, h⟩, rfl⟩

lemma cellR_card {n : Q8} (hn : n ∈ C120) : (cellR n).card = 4 := by
  rw [cellR, card_toFinset_map (W_nodup.filter _) fun x _ y _ h => cornerR_inj h]; exact (rq_corners hn).1

lemma sum_map_smul_vec (k : ℝ) (L : List Q8) : (L.map fun q => k • vecM q).sum = k • vecM (sumQ L) := by
  rw [vecM_sumQ, List.smul_sum, List.map_map]; rfl

lemma centroid_cellR {n : Q8} (hn : n ∈ C120) : centroid (cellR n) = centreR n := by
  rw [centroid, cellR_card hn, cellR, List.sum_toFinset _ (List.Nodup.map_on (fun x _ y _ h => cornerR_inj h)
    (W_nodup.filter _)), List.map_id', show cornerR = fun q => (φ ^ 2 / 2) • vecM q from rfl, sum_map_smul_vec,
    (rq_corners hn).2.1, smul_smul, centreR]
  congr 1; push_cast; ring

/-- Every entry of `R` passes the round check and the clique check. -/
lemma R_length : R.length = 120 := by simp only [R, List.length_zip]; decide +kernel

theorem cliques : ∀ x ∈ R, cliqueRow x = true := by
  apply all_of_chunks R cliqueRow R_length.le
  intro k hk
  interval_cases k
  exacts [clique0, clique1, clique2, clique3, clique4, clique5, clique6, clique7]

lemma R_cover {w : Q8} (hw : w ∈ W) : ∃ x ∈ R, x.1 = w := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  obtain ⟨h1, h2, h3, h4⟩ := R_lengths
  have hl : W.length = (tabD.zip (fD.zip tabNb)).length := by simp only [List.length_zip]; omega
  exact ⟨_, zip_mem_of_idx hl hi, rfl⟩

/-- **Four corners pairwise one edge apart form a cell.** -/
theorem clique_cell {s : Finset R4} (hsub : s ⊆ whiteQueen) (hcard : s.card = 4)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → sqDist a b = (1 / φ) ^ 2) : ∃ n ∈ C120, cellR n = s := by
  have adj : ∀ u v : Q8, cornerR u ∈ s → cornerR v ∈ s → u ≠ v → d2 u v = wE2 := by
    intro u v hus hvs hne
    have h := hpair _ hus _ hvs fun h => hne (cornerR_inj h)
    rw [sqDist_cornerR, ← const_wE2] at h
    exact gval_inj (mul_left_cancel₀ (by have := phi_ne; positivity) h)
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  have h3 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, c, d, hbc, hbd, hcd, hs3⟩ := Finset.card_eq_three.1 h3
  have hb : b ∈ s.erase a := by rw [hs3]; simp
  have hc : c ∈ s.erase a := by rw [hs3]; simp
  have hd : d ∈ s.erase a := by rw [hs3]; simp
  obtain ⟨hba, hbs⟩ := Finset.mem_erase.1 hb
  obtain ⟨hca, hcs⟩ := Finset.mem_erase.1 hc
  obtain ⟨hda, hds⟩ := Finset.mem_erase.1 hd
  obtain ⟨a', ha'W, rfl⟩ := mem_whiteQueen.1 (hsub ha)
  obtain ⟨b', hb'W, rfl⟩ := mem_whiteQueen.1 (hsub hbs)
  obtain ⟨c', hc'W, rfl⟩ := mem_whiteQueen.1 (hsub hcs)
  obtain ⟨d', hd'W, rfl⟩ := mem_whiteQueen.1 (hsub hds)
  have ne : ∀ {u v : Q8}, cornerR u ≠ cornerR v → u ≠ v := fun h e => h (e ▸ rfl)
  have hab := adj a' b' ha hbs (ne hba).symm
  have hac := adj a' c' ha hcs (ne hca).symm
  have had := adj a' d' ha hds (ne hda).symm
  have hbc' := adj b' c' hbs hcs (ne hbc)
  have hbd' := adj b' d' hbs hds (ne hbd)
  have hcd' := adj c' d' hcs hds (ne hcd)
  obtain ⟨x, hxR, hx1⟩ := R_cover ha'W
  obtain ⟨a0, D, f, nb⟩ := x
  simp only at hx1
  subst hx1
  have hrow := rounds _ hxR
  have hcl := cliques _ hxR
  simp only [cliqueRow] at hcl
  simp only [roundP, roundRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrow
  obtain ⟨⟨⟨⟨⟨hD, -⟩, -⟩, -⟩, hN⟩, hE⟩ := hrow
  have nbr : ∀ u ∈ W, d2 a0 u = wE2 → ∃ e ∈ nb, e.1 = u := by
    intro u hu he
    have : u ∈ nb.map (·.1) := by rw [← hN]; exact List.mem_filter.2 ⟨hu, by simp [he]⟩
    exact List.mem_map.1 this
  obtain ⟨eb, heb, rfl⟩ := nbr b' hb'W hab
  obtain ⟨ec, hec, rfl⟩ := nbr c' hc'W hac
  obtain ⟨ed, hed, rfl⟩ := nbr d' hd'W had
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hcl eb heb) ec hec
  simp only [hbc', beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 ed hed
  simp only [hbd', hcd', beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true] at h2
  obtain ⟨n, hnP, hnc, hnd⟩ := h2
  obtain ⟨⟨hEb, -⟩, -⟩ := (hE eb heb).1
  rw [← hEb] at hnP
  obtain ⟨hnD, hnb⟩ := List.mem_filter.1 hnP
  rw [← hD] at hnD
  obtain ⟨hnC, hna⟩ := List.mem_filter.1 hnD
  refine ⟨n, hnC, (Finset.eq_of_subset_of_card_le ?_ (by rw [cellR_card hnC, hcard])).symm⟩
  intro x hx
  by_cases hxa : x = cornerR a0
  · rw [hxa]; exact (mem_cellR ha'W).2 hna
  · have : x ∈ s.erase _ := Finset.mem_erase.2 ⟨hxa, hx⟩
    rw [hs3] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact (mem_cellR hb'W).2 hnb
    · exact (mem_cellR hc'W).2 hnc
    · exact (mem_cellR hd'W).2 hnd

/-- **The cells of the White Queen are the 600 sets `cellR n`.** -/
theorem whiteCells_eq : whiteCells = (C120.map cellR).toFinset := by
  ext s
  simp only [whiteCells, Finset.mem_filter, Finset.mem_powersetCard, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hpair⟩; exact clique_cell hsub hcard hpair
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨fun x hx => ?_, cellR_card hn⟩, fun a ha b hb hab => ?_⟩
    · simp only [cellR, List.mem_toFinset, List.mem_map, List.mem_filter] at hx
      obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hx
      exact mem_whiteQueen.2 ⟨w, hw, rfl⟩
    · simp only [cellR, List.mem_toFinset, List.mem_map] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha
      obtain ⟨v, hv, rfl⟩ := hb
      rw [sqDist_cornerR, (rq_corners hn).2.2.1 u hu v hv fun h => hab (h ▸ rfl), const_wE2]

lemma cellR_inj : ∀ n ∈ C120, ∀ m ∈ C120, cellR n = cellR m → n = m := by
  intro n hn m hm h
  have hf : W.filter (onCell n) = W.filter (onCell m) := by
    apply List.filter_congr; intro w hw
    have h1 := mem_cellR (n := n) hw
    have h2 := mem_cellR (n := m) hw
    rw [h] at h1
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  rw [← (rq_corners hn).2.1, hf, (rq_corners hm).2.1]

theorem redQueen_eq : redQueen = (C120.map centreR).toFinset := by
  rw [redQueen, whiteCells_eq]
  ext x; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, (centroid_cellR hn).symm⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨cellR n, ⟨n, hn, rfl⟩, centroid_cellR hn⟩

/-! ### The edge graphs -/

/-- The corners of `C120`, as corners of the Red Queen. -/
noncomputable def eRed : Fin C120.length ≃ redQueen :=
  Equiv.ofBijective (fun i => ⟨centreR C120[i], by
    rw [redQueen_eq]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)⟩) <| by
    constructor
    · intro i j h
      exact Fin.ext ((C120_nodup'.getElem_inj_iff).1 (centreR_inj (congrArg Subtype.val h)))
    · rintro ⟨x, hx⟩
      have hx' := hx
      rw [redQueen_eq] at hx'
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx')
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
      exact ⟨⟨i, hi⟩, rfl⟩

lemma eRed_apply (i : Fin C120.length) : ((eRed i : redQueen) : R4) = centreR C120[i] := rfl

/-- The edge graph of record 040 and the Red Queen's are isomorphic. -/
noncomputable def isoRed : rqGraph ≃g redQueenGraph where
  toEquiv := eRed
  map_rel_iff' := by
    intro i j
    simp only [redQueenGraph, SimpleGraph.fromRel_adj, ne_eq, Subtype.ext_iff, eRed_apply]
    change _ ↔ d2 C120[i] C120[j] = E2
    rw [sqDist_comm (centreR C120[j]), or_self, sqDist_centreR, ← const_E2]
    constructor
    · rintro ⟨-, h⟩; exact gval_inj (mul_left_cancel₀ (by have := phi_ne; positivity) h)
    · intro h; exact ⟨fun he => edge_ne h (centreR_inj he), by rw [h]⟩

/-- The corners of `W`, as corners of the White Queen. -/
noncomputable def eWhite : Fin W.length ≃ whiteQueen :=
  Equiv.ofBijective (fun i => ⟨cornerR W[i], mem_whiteQueen.2 ⟨_, List.getElem_mem _, rfl⟩⟩) <| by
    constructor
    · intro i j h
      exact Fin.ext ((W_nodup.getElem_inj_iff).1 (cornerR_inj (congrArg Subtype.val h)))
    · rintro ⟨x, hx⟩
      obtain ⟨w, hw, rfl⟩ := mem_whiteQueen.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ⟨⟨i, hi⟩, rfl⟩

lemma eWhite_apply (i : Fin W.length) : ((eWhite i : whiteQueen) : R4) = cornerR W[i] := rfl

noncomputable def isoWhite : wqGraph ≃g whiteGraph where
  toEquiv := eWhite
  map_rel_iff' := by
    intro i j
    simp only [whiteGraph, SimpleGraph.fromRel_adj, ne_eq, Subtype.ext_iff, eWhite_apply]
    change _ ↔ d2 W[i] W[j] = wE2
    rw [sqDist_comm (cornerR W[j]), or_self, sqDist_cornerR, ← const_wE2]
    constructor
    · rintro ⟨-, h⟩; exact gval_inj (mul_left_cancel₀ (by have := phi_ne; positivity) h)
    · intro h; exact ⟨fun he => W_ne_of_edge h (cornerR_inj he), by rw [h]⟩

/-- An edge of the White Queen, through `W`. -/
lemma edge_rep {e : Sym2 whiteQueen} (he : e ∈ whiteGraph.edgeFinset) :
    ∃ u ∈ W, ∃ v ∈ W, d2 u v = wE2 ∧ ∃ x y : whiteQueen, (x : R4) = cornerR u ∧ (y : R4) = cornerR v ∧
      e = s(x, y) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    obtain ⟨u, hu, hxu⟩ := mem_whiteQueen.1 x.2
    obtain ⟨v, hv, hyv⟩ := mem_whiteQueen.1 y.2
    refine ⟨u, hu, v, hv, ?_, x, y, hxu.symm, hyv.symm, rfl⟩
    simp only [whiteGraph, SimpleGraph.fromRel_adj] at he
    rw [sqDist_comm (y : R4), or_self, ← hxu, ← hyv, sqDist_cornerR, ← const_wE2] at he
    exact gval_inj (mul_left_cancel₀ (by have := phi_ne; positivity) he.2)

/-! ### Faces and cells of the Red Queen -/

lemma redFace_eq {u v : Q8} (hu : u ∈ W) (hv : v ∈ W) {x y : whiteQueen} (hx : (x : R4) = cornerR u)
    (hy : (y : R4) = cornerR v) : redFace s(x, y) = ((rqPent u v).map centreR).toFinset := by
  rw [redFace, whiteCells_eq]
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_map, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq, rqPent, List.mem_filter, hx, hy, Bool.and_eq_true]
  constructor
  · rintro ⟨s, ⟨⟨n, hn, rfl⟩, h1, h2⟩, rfl⟩
    exact ⟨n, ⟨hn, (mem_cellR hu).1 h1, (mem_cellR hv).1 h2⟩, (centroid_cellR hn).symm⟩
  · rintro ⟨n, ⟨hn, h1, h2⟩, rfl⟩
    exact ⟨cellR n, ⟨⟨n, hn, rfl⟩, (mem_cellR hu).2 h1, (mem_cellR hv).2 h2⟩, centroid_cellR hn⟩

lemma redCell_eq {t : Q8} (ht : t ∈ W) : redCell (cornerR t) = ((rqCell t).map centreR).toFinset := by
  rw [redCell, whiteCells_eq]
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_map, rqCell, List.mem_filter]
  constructor
  · rintro ⟨s, ⟨⟨n, hn, rfl⟩, h1⟩, rfl⟩
    exact ⟨n, ⟨hn, (mem_cellR ht).1 h1⟩, (centroid_cellR hn).symm⟩
  · rintro ⟨n, ⟨hn, h1⟩, rfl⟩
    exact ⟨cellR n, ⟨⟨n, hn, rfl⟩, (mem_cellR ht).2 h1⟩, centroid_cellR hn⟩

lemma face_rep {P : Finset R4} (hP : P ∈ redFaces) :
    ∃ u ∈ W, ∃ v ∈ W, d2 u v = wE2 ∧ P = ((rqPent u v).map centreR).toFinset := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hP
  obtain ⟨u, hu, v, hv, huv, x, y, hx, hy, rfl⟩ := edge_rep he
  exact ⟨u, hu, v, hv, huv, redFace_eq hu hv hx hy⟩

/-! ### Regular pentagons and dodecahedra -/

lemma pent_dists : ∀ i : Fin 5, d2 (pent.getD i q0) (pent.getD ↑(i + 1) q0) = (8, -4) ∧
    d2 (pent.getD i q0) (pent.getD ↑(i + 2) q0) = (4, 0) := by decide +kernel

lemma pent_length : pent.length = 5 := by decide

/-- A matching of five cells with the model pentagon gives a regular pentagon of side `1/4`. -/
lemma pentagon_regular {T : List Q8} (hT : T.Nodup) {g : List ℕ} (hm : matchOK pent T g (1, 0) (2, -1) = true) :
    IsRegularPentagon ((T.map centreR).toFinset) (1 / 4) := by
  simp only [matchOK, permOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, pent_length] at hm
  obtain ⟨⟨hlen, ⟨hgl, hgn⟩, hglt⟩, hd⟩ := hm
  have hg : ∀ i : Fin 5, g.getD i 0 < 5 := fun i => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hglt _ (List.getElem_mem _)
  let p : Fin 5 → R4 := fun i => centreR (T.getD (g.getD i 0) q0)
  have hT' : ∀ i : Fin 5, T.getD (g.getD i 0) q0 = T[g.getD i 0]'(by have := hg i; omega) :=
    fun i => List.getD_eq_getElem _ _ _
  have hinj : Function.Injective p := by
    intro i j h
    have h1 := centreR_inj h
    rw [hT', hT'] at h1
    have h2 := (hT.getElem_inj_iff).1 h1
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h2
    exact Fin.ext (by have := (hgn.getElem_inj_iff).1 h2; exact this)
  refine ⟨p, hinj, ?_, fun i => ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_map_centreR.2 (by rw [hT']; exact List.getElem_mem _)
    · rw [Finset.card_image_of_injective _ hinj, card_toFinset_map hT fun x _ y _ h => centreR_inj h]
      simp; omega
  · have key : ∀ j : Fin 5, sqDist (p i) (p j) = (φ / 8) ^ 2 * gval (d2 (pent.getD i q0) (pent.getD j q0)) := by
      intro j
      simp only [p, sqDist_centreR]
      rw [← const_match, ← hd i (by omega) j (by omega), gmul_one]
    refine ⟨by rw [key, (pent_dists i).1, const_side], by rw [key, (pent_dists i).2]; simp only [gval]; push_cast; ring⟩

lemma dod_flat : ∀ q ∈ dod, q.a3 = 0 ∧ q.b3 = 0 := by decide

lemma dodR_inj : ∀ p ∈ dod, ∀ q ∈ dod, dodR p = dodR q → p = q := by
  intro p hp q hq h
  apply vec_inj; funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · simp [vec, Q8.c, (dod_flat p hp).1, (dod_flat p hp).2, (dod_flat q hq).1, (dod_flat q hq).2]

lemma dod_nodup : dod.Nodup := by decide

lemma sqDist_dodR {p q : Q8} (hp : p ∈ dod) (hq : q ∈ dod) : sqDist (dodR p) (dodR q) = gval (d2 p q) := by
  rw [← rd2_vec, Fin.sum_univ_four, sqDist, Fin.sum_univ_three]
  simp [dodR, vec, Q8.c, gval, (dod_flat p hp).1, (dod_flat p hp).2, (dod_flat q hq).1, (dod_flat q hq).2]

/-- A matching of twenty cells with the model dodecahedron gives a similar copy, factor `φ/8`. -/
lemma dodecahedron_similar {T : List Q8} (hT : T.Nodup) {f : List ℕ}
    (hm : matchOK dod T f (1, 0) (2, -1) = true) :
    IsSimilarTo ((T.map centreR).toFinset) dodecahedron (φ / 8) := by
  have hdl : dod.length = 20 := dod_length
  simp only [matchOK, permOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, hdl] at hm
  obtain ⟨⟨hlen, ⟨hfl, hfn⟩, hflt⟩, hd⟩ := hm
  set L := dod.map dodR with hL
  have hLn : L.Nodup := List.Nodup.map_on dodR_inj dod_nodup
  have hLl : L.length = 20 := by rw [hL, List.length_map, hdl]
  have hf : ∀ i < 20, f.getD i 0 < 20 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hflt _ (List.getElem_mem _)
  let F : R3 → R4 := fun x => centreR (T.getD (f.getD (L.idxOf x) 0) q0)
  have hidx : ∀ i (hi : i < 20), L.idxOf (L[i]'(by omega)) = i := fun i hi => hLn.idxOf_getElem i (by omega)
  have hmem : ∀ x ∈ (L.toFinset : Set R3), ∃ i, ∃ hi : i < 20, L[i]'(by omega) = x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
    exact ⟨i, by omega, rfl⟩
  have hTi : ∀ i (hi : i < 20), f.getD i 0 < T.length := fun i hi => by rw [← hlen]; exact hf i hi
  have hFi : ∀ i (hi : i < 20), F (L[i]'(by rw [hLl]; exact hi)) = centreR (T.getD (f.getD i 0) q0) := by
    intro i hi; show centreR (T.getD (f.getD (L.idxOf _) 0) q0) = _; rw [hidx i hi]
  have hFinj : ∀ i (hi : i < 20) j (hj : j < 20), F (L[i]'(by rw [hLl]; exact hi)) =
      F (L[j]'(by rw [hLl]; exact hj)) → i = j := by
    intro i hi j hj h
    rw [hFi i hi, hFi j hj] at h
    have h1 := centreR_inj h
    rw [List.getD_eq_getElem T q0 (hTi i hi), List.getD_eq_getElem T q0 (hTi j hj)] at h1
    have h2 := (hT.getElem_inj_iff).1 h1
    rw [List.getD_eq_getElem f 0 (by omega), List.getD_eq_getElem f 0 (by omega)] at h2
    exact (hfn.getElem_inj_iff).1 h2
  have hmaps : Set.MapsTo F (L.toFinset : Set R3) ((T.map centreR).toFinset : Set R4) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := hmem x hx
    rw [hFi i hi, List.getD_eq_getElem T q0 (hTi i hi)]; exact mem_map_centreR.2 (List.getElem_mem _)
  have hinjon : Set.InjOn F (L.toFinset : Set R3) := by
    intro x hx y hy h
    obtain ⟨i, hi, rfl⟩ := hmem x hx
    obtain ⟨j, hj, rfl⟩ := hmem y hy
    have := hFinj i hi j hj h; subst this; rfl
  rw [dodecahedron_eq]
  refine ⟨F, ⟨hmaps, hinjon, ?_⟩, ?_⟩
  · have himg : L.toFinset.image F = (T.map centreR).toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hmaps (Finset.mem_coe.2 hx)
      · rw [Finset.card_image_of_injOn hinjon, List.toFinset_card_of_nodup hLn, hLl,
          card_toFinset_map hT fun x _ y _ h => centreR_inj h]
        omega
    intro y hy
    rw [← himg, Finset.coe_image] at hy
    exact hy
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := hmem x hx
    obtain ⟨j, hj, rfl⟩ := hmem y hy
    rw [hFi i hi, hFi j hj, sqDist_centreR]
    have e := hd i (by omega) j (by omega)
    rw [gmul_one] at e
    have hiL : L[i]'(by omega) = dodR (dod[i]'(by omega)) := List.getElem_map _
    have hjL : L[j]'(by omega) = dodR (dod[j]'(by omega)) := List.getElem_map _
    rw [e, const_match, hiL, hjL, sqDist_dodR (List.getElem_mem _) (List.getElem_mem _)]
    simp only [List.getD_eq_getElem _ _ (by omega : i < dod.length),
      List.getD_eq_getElem _ _ (by omega : j < dod.length)]

end Queens.Proof
