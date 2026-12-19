module

public import Queens.Proofs

@[expose] public section

/-!
# The White Queen and the Red Queen: controls

Each headline has a perturbed statement that is proved false. The three geometric ones test the definitions
themselves: an odd ordering of `(φ/2, 1/2, 1/(2φ), 0)` is not a corner of the White Queen (the even orderings matter);
the least distances `1/φ` and `1/4` are attained (they are not mere lower bounds). The numerical ones refute the
neighbouring counts.
-/

namespace Queens.Proof

open Finset Rec079 Rec040

local notation "φ" => Real.goldenRatio

/-- An odd ordering of the third kind of corner is not a corner of the White Queen. -/
theorem ctrl_odd_ordering : (![1 / 2, φ / 2, 1 / (2 * φ), 0] : R4) ∉ whiteQueen := by
  intro h
  obtain ⟨w, hw, he⟩ := mem_whiteQueen.1 h
  have e : (![1 / 2, φ / 2, 1 / (2 * φ), 0] : R4) = cornerR (toQ8τ ![(2, -1), (-1, 1), (-3, 2), (0, 0)]) := by
    rw [cornerR_toQ8]; funext i; fin_cases i <;> simp [cR_phi, cR_half, cR_iphi, cR_zero]
  rw [e] at he
  have hn : toQ8τ ![(2, -1), (-1, 1), (-3, 2), (0, 0)] ∉ W := by decide +kernel
  exact hn (cornerR_inj he ▸ hw)

/-- The least distance `1/φ` of the White Queen is attained. -/
theorem ctrl_white_dist : ¬ ∀ x ∈ whiteQueen, ∀ y ∈ whiteQueen, x ≠ y → (1 / φ) ^ 2 < sqDist x y := by
  intro h
  obtain ⟨hu, v, hv, hd⟩ : (⟨-4, 2, 0, 0, 0, 0, 0, 0⟩ : Q8) ∈ W ∧
      ∃ v ∈ W, d2 ⟨-4, 2, 0, 0, 0, 0, 0, 0⟩ v = wE2 := by decide +kernel
  have := h _ (mem_whiteQueen.2 ⟨_, hu, rfl⟩) _ (mem_whiteQueen.2 ⟨_, hv, rfl⟩)
    (fun e => W_ne_of_edge hd (cornerR_inj e))
  rw [sqDist_cornerR, hd, const_wE2] at this
  exact lt_irrefl _ this

/-- The least distance `1/4` of the Red Queen is attained. -/
theorem ctrl_red_dist : ¬ ∀ x ∈ redQueen, ∀ y ∈ redQueen, x ≠ y → (1 / 4) ^ 2 < sqDist x y := by
  intro h
  obtain ⟨hn, m, hm, hnm⟩ : dC ∈ C120 ∧ ∃ m ∈ C120, d2 dC m = E2 := by decide +kernel
  have hmem : ∀ q ∈ C120, centreR q ∈ redQueen := fun q hq => by
    rw [redQueen_eq]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
  have := h _ (hmem _ hn) _ (hmem m hm) (fun e => edge_ne hnm (centreR_inj e))
  rw [sqDist_centreR, hnm, const_E2] at this
  exact lt_irrefl _ this

/-- The centre of a cell of the Red Queen is not the corner of the White Queen itself. -/
theorem ctrl_cell_centre : ∀ w ∈ whiteQueen, centroid (redCell w) ≠ w := by
  intro w hw h
  rw [(redCell_dodecahedron' w hw).2.2] at h
  have hc : (2 + 3 * φ) / 8 - 1 ≠ 0 := by have := Real.goldenRatio_lt_two; intro e; linarith
  have h0 : ((2 + 3 * φ) / 8 - 1) • w = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact hc h1
  · have := (whiteQueen_card'.2 w hw); rw [h1] at this; simp [inner4] at this

theorem ctrl_counts : whiteQueen.card ≠ 600 ∧ whiteCells.card ≠ 120 ∧ redQueen.card ≠ 120 ∧
    redQueenGraph.edgeFinset.card ≠ 720 ∧ redFaces.card ≠ 1200 ∧ (whiteQueen.image redCell).card ≠ 600 := by
  rw [whiteQueen_card'.1, whiteCells_card', redQueen_card', redQueen_edges', redFaces_card', redCells_card']
  decide

end Queens.Proof
