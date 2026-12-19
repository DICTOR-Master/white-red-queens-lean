module

public import Queens.Rec040.RoundDefs
public import Queens.Rec040.Meaning

@[expose] public section

/-! # Record 040: what the rows round the corners of the White Queen mean -/

namespace Rec040

open Rec079

/-- The cell of the Red Queen at the corner `w` of the White Queen: the cells of the White Queen on `w` (their normals,
which are corners of the Red Queen). -/
def rqCell (w : Q8) : List Q8 := C120.filter fun n => onCell n w

/-- The pentagon of the Red Queen at the edge `w w'` of the White Queen: the cells of the White Queen on both. -/
def rqPent (w w' : Q8) : List Q8 := C120.filter fun n => onCell n w && onCell n w'

lemma R_lengths : W.length = 120 ∧ tabD.length = 120 ∧ fD.length = 120 ∧ tabNb.length = 120 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma tabNb_twelve : tabNb.all (fun nb => nb.length == 12) = true := by decide +kernel

lemma dod_length : dod.length = 20 := by decide

lemma W_ne_of_edge {w w' : Q8} (h : d2 w w' = wE2) : w ≠ w' := by
  rintro rfl; rw [d2_self'] at h; exact absurd h (by decide)

section Round

variable (hR : ∀ x ∈ R, roundP x = true)
include hR

lemma round_of_mem {w : Q8} (hw : w ∈ W) :
    ∃ D f nb, nb ∈ tabNb ∧ roundRow w D f nb = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  obtain ⟨h1, h2, h3, h4⟩ := R_lengths
  have hi' : i < R.length := by simp only [R, List.length_zip]; omega
  have h := hR _ (List.getElem_mem hi')
  simp only [R, List.getElem_zip, roundP] at h
  exact ⟨_, _, _, List.getElem_mem (by omega), h⟩

/-- **The cells of the Red Queen are regular dodecahedra.** At every corner `w` of the White Queen, her twenty cells
on `w` (`rqCell w`) match the regular dodecahedron `dod` (all squared distances times `2 − φ`, so edge `E2`), sum
to `(20 + 30φ) w` (centre on the axis of `w`), and `w` is the only corner of the White Queen on all twenty. -/
lemma cell_dodecahedron {w : Q8} (hw : w ∈ W) :
    (rqCell w).length = 20 ∧ (∃ f, matchOK dod (rqCell w) f (1, 0) (2, -1) = true) ∧
      sumQ (rqCell w) = smul8 (20, 30) w ∧ ∀ u ∈ W, (∀ n ∈ rqCell w, onCell n u = true) → u = w := by
  obtain ⟨D, f, nb, -, h⟩ := round_of_mem hR hw
  simp only [roundRow, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hD, hm⟩, hs⟩, h1⟩, -⟩, -⟩ := h
  have hD' : rqCell w = D := hD
  rw [hD']
  have hlen : D.length = 20 := by
    have := hm; simp only [matchOK, Bool.and_eq_true, beq_iff_eq] at this; rw [← this.1.1, dod_length]
  refine ⟨hlen, ⟨f, hm⟩, hs, ?_⟩
  intro u hu hall
  have hwL : w ∈ W.filter (fun u => D.all fun n => onCell n u) := by
    rw [List.mem_filter, List.all_eq_true]; refine ⟨hw, fun n hn => ?_⟩
    rw [← hD'] at hn; exact (List.mem_filter.1 hn).2
  have huL : u ∈ W.filter (fun u => D.all fun n => onCell n u) := by
    rw [List.mem_filter, List.all_eq_true]; exact ⟨hu, fun n hn => hall n (hD' ▸ hn)⟩
  exact one_list h1 hwL huL

/-- **Twelve edges at every corner of the White Queen.** -/
lemma wq_degree {w : Q8} (hw : w ∈ W) : (W.filter fun u => d2 w u == wE2).length = 12 := by
  obtain ⟨D, f, nb, hnb, h⟩ := round_of_mem hR hw
  simp only [roundRow, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]
  have := List.all_eq_true.1 tabNb_twelve nb hnb
  simpa using this

/-- **The pentagons of the Red Queen.** For every edge `w w'` of the White Queen, exactly five of her cells contain
both corners; they match a regular pentagon (a face of `dod`, squared distances times `2 − φ`); and the corners of
the White Queen on all five are exactly `w` and `w'`: the pentagon lies in exactly two cells of the Red Queen,
`rqCell w` and `rqCell w'`. -/
lemma pentagon {w w' : Q8} (hw : w ∈ W) (hw' : w' ∈ W) (he : d2 w w' = wE2) :
    (rqPent w w').length = 5 ∧ (∃ g, matchOK pent (rqPent w w') g (1, 0) (2, -1) = true) ∧
      ∀ u ∈ W, (∀ n ∈ rqPent w w', onCell n u = true) ↔ (u = w ∨ u = w') := by
  obtain ⟨D, f, nb, -, h⟩ := round_of_mem hR hw
  simp only [roundRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hD, -⟩, -⟩, -⟩, hnb⟩, hall⟩ := h
  have hmem : w' ∈ nb.map (·.1) := by rw [← hnb, List.mem_filter]; exact ⟨hw', by simpa using he⟩
  obtain ⟨e, he1, rfl⟩ := List.mem_map.1 hmem
  have := hall e he1
  obtain ⟨⟨⟨hP, h5⟩, hm⟩, h2⟩ := this
  have hPe : rqPent w e.1 = e.2.1 := by
    rw [← hP, ← hD, rqPent, List.filter_filter]
    apply List.filter_congr; intro n _; rw [Bool.and_comm]
  rw [hPe]
  refine ⟨h5, ⟨_, hm⟩, fun u hu => ⟨fun hallu => ?_, ?_⟩⟩
  · have hwL : w ∈ W.filter (fun u => e.2.1.all fun n => onCell n u) := by
      rw [List.mem_filter, List.all_eq_true]; refine ⟨hw, fun n hn => ?_⟩
      rw [← hPe, rqPent, List.mem_filter, Bool.and_eq_true] at hn; exact hn.2.1
    have hw'L : e.1 ∈ W.filter (fun u => e.2.1.all fun n => onCell n u) := by
      rw [List.mem_filter, List.all_eq_true]; refine ⟨hw', fun n hn => ?_⟩
      rw [← hPe, rqPent, List.mem_filter, Bool.and_eq_true] at hn; exact hn.2.2
    have huL : u ∈ W.filter (fun u => e.2.1.all fun n => onCell n u) := by
      rw [List.mem_filter, List.all_eq_true]; exact ⟨hu, hallu⟩
    exact two_list h2 hwL hw'L (W_ne_of_edge he) huL
  · rintro (rfl | rfl) n hn <;> rw [← hPe, rqPent, List.mem_filter, Bool.and_eq_true] at hn
    · exact hn.2.1
    · exact hn.2.2

/-- Distinct edges of the White Queen give distinct pentagons. -/
lemma pentagon_inj {w w' v v' : Q8} (hw : w ∈ W) (hw' : w' ∈ W) (he : d2 w w' = wE2) (hv : v ∈ W) (hv' : v' ∈ W)
    (hf : d2 v v' = wE2) (hP : rqPent w w' = rqPent v v') : (v = w ∨ v = w') ∧ (v' = w ∨ v' = w') := by
  have h1 := (pentagon hR hw hw' he).2.2
  have h2 := (pentagon hR hv hv' hf).2.2
  refine ⟨(h1 v hv).1 ?_, (h1 v' hv').1 ?_⟩
  · rw [hP]; exact (h2 v hv).2 (Or.inl rfl)
  · rw [hP]; exact (h2 v' hv').2 (Or.inr rfl)

/-- Distinct corners of the White Queen give distinct cells of the Red Queen. -/
lemma cell_inj {w v : Q8} (hw : w ∈ W) (hv : v ∈ W) (h : rqCell w = rqCell v) : w = v := by
  have := (cell_dodecahedron hR hw).2.2.2 v hv
  refine (this fun n hn => ?_).symm
  rw [h] at hn; exact (List.mem_filter.1 hn).2

end Round

end Rec040
