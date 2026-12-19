module

public import Mathlib

@[expose] public section

/-!
# Checks split into one-row pieces

A kernel check `L.all p = true` over a long list is proved row by row: one `decide +kernel` per row, each its own
auxiliary declaration, so that every independent checker handles one small declaration at a time.
-/

namespace Queens.Chunks

/-- A check over the window `(L.drop a).take n` follows from the checks of its single rows. -/
theorem all_take_rows {α : Type*} (L : List α) (p : α → Bool) (a n : ℕ)
    (h : ∀ j < n, ((L.drop (a + j)).take 1).all p = true) : ((L.drop a).take n).all p = true := by
  rw [List.all_eq_true]; intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < n ∧ a + i < L.length := by simp only [List.length_take, List.length_drop] at hi; omega
  have h1 : 0 < ((L.drop (a + i)).take 1).length := by simp; omega
  have := List.all_eq_true.1 (h i hi'.1) _ (List.getElem_mem h1)
  simpa [List.getElem_take, List.getElem_drop] using this

/-- A check over a whole list of length `N` follows from the checks of its single rows. -/
theorem all_of_rows {α : Type*} (L : List α) (p : α → Bool) (N : ℕ) (hN : L.length = N)
    (h : ∀ j < N, ((L.drop j).take 1).all p = true) : L.all p = true := by
  have := all_take_rows L p 0 N (by simpa using h)
  rwa [List.drop_zero, List.take_of_length_le hN.le] at this

/-- A statement about every member of a list of length `N` follows from the statements about its single rows. -/
theorem forall_mem_of_rows {α : Type*} (L : List α) (P : α → Prop) (N : ℕ) (hN : L.length = N)
    (h : ∀ j < N, ∀ x ∈ (L.drop j).take 1, P x) : ∀ x ∈ L, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 : 0 < ((L.drop i).take 1).length := by simp; omega
  have := h i (by omega) _ (List.getElem_mem h1)
  simpa [List.getElem_take, List.getElem_drop] using this

end Queens.Chunks
