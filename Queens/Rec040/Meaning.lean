module

public import Queens.Rec040.Defs

@[expose] public section

/-! # Record 040: what the rows mean (general lemmas; the only computations are small `decide`s on the tables) -/

namespace Rec040

open Rec079 Finset

/-! ### Arithmetic facts -/

lemma d2_expand (p q : Q8) : d2 p q = dot8 p p + dot8 q q - (dot8 p q + dot8 p q) := by
  simp only [d2, dot8, sub8, gmul]
  ext <;> simp <;> ring

lemma dot8_comm (p q : Q8) : dot8 p q = dot8 q p := by simp only [dot8, gmul]; ext <;> simp <;> ring

lemma d2_comm (p q : Q8) : d2 p q = d2 q p := by rw [d2_expand, d2_expand, dot8_comm p q]; abel

lemma d2_self' (p : Q8) : d2 p p = (0, 0) := by simp [d2, sub8, dot8, gmul]

lemma norm_of_mem {n : Q8} (hn : n ∈ C120) : dot8 n n = (8, 0) := by
  have := List.all_eq_true.1 C120_norm n hn
  simpa using this

/-- On the sphere of radius √8, two corners are one edge `E2` apart exactly when `dot8 = eDot`. -/
lemma d2_eq_E2_iff {n m : Q8} (hn : n ∈ C120) (hm : m ∈ C120) : d2 n m = E2 ↔ dot8 n m = eDot := by
  rw [d2_expand, norm_of_mem hn, norm_of_mem hm]
  obtain ⟨a, b⟩ := dot8 n m
  simp only [E2, eDot, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

lemma dotVals_le : ∀ v ∈ dotVals, gval v ≤ 2 := by
  have h : dotVals.all (fun v => v == (2, 0) || glt v (2, 0)) = true := by decide
  intro v hv
  have := List.all_eq_true.1 h v hv
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with rfl | h2
  · simp [gval]
  · have := (glt_iff _ _).1 h2; simp only [gval] at this ⊢; push_cast at this ⊢; linarith

/-- Real meaning of `sumQ`. -/
lemma vec_sumQ (L : List Q8) : vec (sumQ L) = (L.map vec).sum := by
  induction L with
  | nil => funext i; fin_cases i <;> simp [sumQ, vec, Q8.c, q0, gval]
  | cons a L ih => simp only [sumQ, List.foldr_cons] at ih ⊢; rw [vec_add, ih]; simp

/-! ### Small list lemmas -/

lemma card_filter_idx {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin L.length => p L[i])).card = (L.filter p).length := by
  rw [Finset.card_filter]
  simp only [Fin.getElem_fin]
  rw [Fin.sum_univ_fun_getElem L (fun a => if p a = true then 1 else 0)]
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [List.filter_cons, h, ih, Nat.add_comm]

lemma two_list {α : Type*} {L : List α} {a b u : α} (hL : L.length = 2) (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) (hu : u ∈ L) : u = a ∨ u = b := by
  match L, hL with
  | [x, y], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hu
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hu with rfl | rfl <;> simp_all

lemma one_list {α : Type*} {L : List α} {a u : α} (hL : L.length = 1) (ha : a ∈ L) (hu : u ∈ L) : u = a := by
  match L, hL with
  | [x], _ => simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu; rw [ha, hu]

/-- An element of a list zipped with a list of the same length. -/
lemma zip_mem_of_idx {α β : Type*} {L : List α} {M : List β} (hLM : L.length = M.length) {i : ℕ}
    (hi : i < L.length) : (L[i], M[i]'(hLM ▸ hi)) ∈ L.zip M := by
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp only [List.length_zip]; omega, by rw [List.getElem_zip]⟩

/-! ### Unpacking the rows -/

lemma cellRow_parts {n : Q8} {F : List Q8} (h : cellRow n F = true) :
    W.filter (onCell n) = F ∧ (∀ w ∈ W, dot8 n w ∈ dotVals) ∧
      (∀ a ∈ F, ∀ b ∈ F, a = b ∨ d2 a b = wE2) ∧ sumQ F = n := by
  simp only [cellRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.elem_iff, Bool.or_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma edgeRow_parts {n : Q8} {F : List Q8} (h : edgeRow n F = true) :
    (C120.filter (· == n)).length = 1 ∧ (C120.filter fun m => dot8 n m == eDot).length = 4 ∧
      ∀ p ∈ C120.zip tabF, (dot8 n p.1 == eDot) = (n != p.1 && (F.filter (p.2.elem ·)).length == 3) := by
  simp only [edgeRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma tabF_length : tabF.length = 600 := by decide +kernel

lemma tabF_four : tabF.all (fun F => F.length == 4) = true := by decide +kernel

/-! ### From the rows to statements -/

section Rows

variable (hrows : ∀ p ∈ C120.zip tabF, rowOK p.1 p.2 = true)
include hrows

lemma row_and_mem {n : Q8} (hn : n ∈ C120) :
    rowOK n (W.filter (onCell n)) = true ∧ (n, W.filter (onCell n)) ∈ C120.zip tabF := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  have hlen : C120.length = tabF.length := by rw [C120_length, tabF_length]
  have hmem := zip_mem_of_idx hlen hi
  have h := hrows _ hmem
  have hF : W.filter (onCell C120[i]) = tabF[i]'(hlen ▸ hi) := by
    rw [rowOK, Bool.and_eq_true] at h; exact (cellRow_parts h.1).1
  rw [hF]; exact ⟨h, hmem⟩

/-- **The cells of the White Queen.** For every corner `n` of the Red Queen, exactly four corners of the White Queen
lie on the hyperplane `dot8 n · = 2`, all others on one side of it (`≤ 2`); the four are pairwise one edge apart
(a regular tetrahedron) and sum to `n`: `n` is four times the centre of that cell. -/
lemma cell_facts {n : Q8} (hn : n ∈ C120) :
    (W.filter (onCell n)).length = 4 ∧ sumQ (W.filter (onCell n)) = n ∧
      (∀ a ∈ W.filter (onCell n), ∀ b ∈ W.filter (onCell n), a ≠ b → d2 a b = wE2) ∧
      ∀ w ∈ W, gval (dot8 n w) ≤ 2 := by
  obtain ⟨h, hmem⟩ := row_and_mem hrows hn
  have h4 := List.all_eq_true.1 tabF_four _ (List.of_mem_zip hmem).2
  simp only [beq_iff_eq] at h4
  rw [rowOK, Bool.and_eq_true] at h
  obtain ⟨-, hv, hd, hs⟩ := cellRow_parts h.1
  refine ⟨h4, hs, ?_, fun w hw => dotVals_le _ (hv w hw)⟩
  intro a ha b hb hab; rcases hd a ha b hb with h | h
  · exact absurd h hab
  · exact h

omit hrows in
/-- The common corners of two cells, through the listed corners. -/
lemma common_eq (n m : Q8) :
    (W.filter (onCell n)).filter (fun x => (W.filter (onCell m)).elem x) =
      W.filter (fun w => onCell n w && onCell m w) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  have : (W.filter (onCell m)).elem x = onCell m x := by
    rw [Bool.eq_iff_iff, List.elem_iff, List.mem_filter]; simp [hx]
  rw [this, Bool.and_comm]

/-- **Edges of the Red Queen.** Two corners are one edge apart exactly when they are distinct and their cells of the
White Queen share three corners (a triangle). -/
lemma edge_iff {n m : Q8} (hn : n ∈ C120) (hm : m ∈ C120) :
    d2 n m = E2 ↔ n ≠ m ∧ (W.filter (fun w => onCell n w && onCell m w)).length = 3 := by
  have h := (row_and_mem hrows hn).1
  rw [rowOK, Bool.and_eq_true] at h
  have hz := (edgeRow_parts h.2).2.2 _ (row_and_mem hrows hm).2
  simp only at hz
  rw [common_eq] at hz
  rw [d2_eq_E2_iff hn hm]
  constructor
  · intro he
    have : (dot8 n m == eDot) = true := by simp [he]
    rw [hz] at this; simpa using this
  · intro ⟨hne, h3⟩
    have : (dot8 n m == eDot) = true := by rw [hz]; simp [hne, h3]
    simpa using this

/-- **Four edges at every corner.** -/
lemma degree_four {n : Q8} (hn : n ∈ C120) : (C120.filter fun m => d2 n m == E2).length = 4 := by
  have h := (row_and_mem hrows hn).1
  rw [rowOK, Bool.and_eq_true] at h
  rw [← (edgeRow_parts h.2).2.1]; congr 1
  apply List.filter_congr; intro m hm
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact d2_eq_E2_iff hn hm

/-- The 600 corners are distinct. -/
lemma C120_nodup : C120.Nodup := by
  rw [List.nodup_iff_count_le_one]; intro a
  by_cases ha : a ∈ C120
  · have h := (row_and_mem hrows ha).1
    rw [rowOK, Bool.and_eq_true] at h
    rw [List.count_eq_length_filter]; exact (edgeRow_parts h.2).1.le
  · rw [List.count_eq_zero.2 ha]; omega

end Rows

end Rec040
