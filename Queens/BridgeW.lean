module

public import Queens.Statement
public import Queens.Chunks
public import Queens.Rec040.Tables

@[expose] public section

/-!
# The White Queen and the Red Queen: from the readable coordinates to the exact lists

The readable definitions of `Queens.Statement` live in `ℝ⁴`; the checks of records 079 and 040 run on exact lists over
`ℤ[φ]` (`Q8`, eight whole numbers). Here: `ℤ[φ] → ℝ` is injective (φ is irrational, `gval_inj`); the corner `w` of the
list `W` (doubled, scaled) is the point `cornerR w = (φ²/2) • vec w` of the White Queen, the cell normal `n` of `C120`
gives the point `centreR n = (φ²/8) • vec n` of the Red Queen; the readable White Queen is exactly the image of `W`
(`whiteQueen_eq`) and the readable model dodecahedron the image of the model `dod` (`dodecahedron_eq`). The
membership checks are `decide +kernel` over all orderings and sign changes.
-/

namespace Queens.Proof

open Finset Rec079 Rec040

local notation "φ" => Real.goldenRatio

/-! ### Arithmetic of `ℤ[φ]` in `ℝ` -/

lemma phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

lemma phi_pos : 0 < φ := Real.goldenRatio_pos

lemma phi_ne : φ ≠ 0 := phi_pos.ne'

lemma gval_inj {c d : G} (h : gval c = gval d) : c = d := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  simp only [gval] at h
  by_cases hb : b = b'
  · subst hb
    have : (a : ℝ) = a' := by linarith
    exact Prod.ext (by exact_mod_cast this) rfl
  · exfalso
    have hb' : (b : ℝ) - b' ≠ 0 := by
      intro e; exact hb (by exact_mod_cast sub_eq_zero.1 e)
    apply Real.goldenRatio_irrational
    refine ⟨((a' - a : ℤ) : ℚ) / ((b - b' : ℤ) : ℚ), ?_⟩
    push_cast; rw [div_eq_iff hb']; linarith

lemma gval_neg (c : G) : gval (-c) = -gval c := by
  simp only [gval, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

lemma gval_zero : gval (0 : G) = 0 := by simp [gval]

lemma gmul_one (c : G) : gmul (1, 0) c = c := by
  obtain ⟨a, b⟩ := c; simp [gmul]

lemma vec_inj {p q : Q8} (h : vec p = vec q) : p = q := by
  have h0 := gval_inj (congrFun h 0)
  have h1 := gval_inj (congrFun h 1)
  have h2 := gval_inj (congrFun h 2)
  have h3 := gval_inj (congrFun h 3)
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ := p
  obtain ⟨a0', b0', a1', b1', a2', b2', a3', b3'⟩ := q
  simp only [Q8.c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq] at h0 h1 h2 h3
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := h3
  rfl

/-! ### Points of the two Queens -/

/-- The swap of the last two coordinates. The lists of records 079 and 040 hold the mirror image of the White
Queen of the Challenge (their 96 corners of the third kind are the odd orderings); this reflection, which fixes the
corner `corner0`, carries one to the other and keeps all distances. -/
def τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma τ_τ (i : Fin 4) : τ (τ i) = i := Equiv.swap_apply_self _ _ _

/-- The point of a record, reflected by `τ`. -/
noncomputable def vecM (q : Q8) : R4 := fun i => vec q (τ i)

lemma vecM_inj {p q : Q8} (h : vecM p = vecM q) : p = q := by
  apply vec_inj; funext i
  have := congrFun h (τ i); simpa only [vecM, τ_τ] using this

/-- The corner of the White Queen given by the doubled, scaled corner `w` of the list `W`. -/
noncomputable def cornerR (w : Q8) : R4 := (φ ^ 2 / 2) • vecM w

/-- The corner of the Red Queen given by the cell normal `n` of the list `C120`. -/
noncomputable def centreR (n : Q8) : R4 := (φ ^ 2 / 8) • vecM n

lemma smul_vec_inj {k : ℝ} (hk : k ≠ 0) {p q : Q8} (h : k • vecM p = k • vecM q) : p = q :=
  vecM_inj (smul_right_injective _ hk h)

lemma cornerR_inj {p q : Q8} (h : cornerR p = cornerR q) : p = q :=
  smul_vec_inj (by have := phi_ne; positivity) h

lemma centreR_inj {p q : Q8} (h : centreR p = centreR q) : p = q :=
  smul_vec_inj (by have := phi_ne; positivity) h

lemma sum_τ (f : Fin 4 → ℝ) : ∑ i, f (τ i) = ∑ i, f i := Equiv.sum_comp τ f

lemma sqDist_smul_vec (k : ℝ) (p q : Q8) : sqDist (k • vecM p) (k • vecM q) = k ^ 2 * gval (d2 p q) := by
  simp only [sqDist, vecM, Pi.smul_apply, smul_eq_mul]
  rw [← rd2_vec, Finset.mul_sum, ← sum_τ (fun i => k ^ 2 * (vec p i - vec q i) ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma vecM_add (p q : Q8) : vecM (add8 p q) = vecM p + vecM q := by
  funext i; simp only [vecM, vec_add, Pi.add_apply]

lemma vecM_smul (t : G) (q : Q8) : vecM (smul8 t q) = gval t • vecM q := by
  funext i; simp only [vecM, vec_smul, Pi.smul_apply]

/-! ### Constants -/

lemma phi4 : φ ^ 4 = 3 * φ + 2 := by linear_combination (φ ^ 2 + φ + 2) * phi_sq

lemma phi3 : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * phi_sq

lemma inv_phi : 1 / φ = φ - 1 := by
  rw [div_eq_iff phi_ne]; linear_combination (-1 : ℝ) * phi_sq

/-- The squared edge of the White Queen. -/
lemma const_wE2 : (φ ^ 2 / 2) ^ 2 * gval wE2 = (1 / φ) ^ 2 := by
  rw [inv_phi]; simp only [wE2, gval]; push_cast
  linear_combination (-8 * φ ^ 3 + 5 * φ ^ 2 - 3 * φ + 1) * phi_sq

/-- The squared edge of the Red Queen. -/
lemma const_E2 : (φ ^ 2 / 8) ^ 2 * gval E2 = (1 / 4) ^ 2 := by
  simp only [E2, gval]; push_cast
  linear_combination (-3 * φ ^ 3 / 16 + φ ^ 2 / 8 - φ / 16 + 1 / 16) * phi_sq

/-- The factor `2 − φ` of the matchings with the model, carried to the Red Queen. -/
lemma const_match (x : G) : (φ ^ 2 / 8) ^ 2 * gval (gmul (2, -1) x) = (φ / 8) ^ 2 * gval x := by
  have h : (φ ^ 2 / 8) ^ 2 * gval (2, -1) = (φ / 8) ^ 2 := by
    simp only [gval]; push_cast; linear_combination (-φ ^ 3 / 64 + φ ^ 2 / 64) * phi_sq
  rw [gval_mul, ← mul_assoc, h]

lemma const_side : (φ / 8) ^ 2 * gval (8, -4) = (1 / 4) ^ 2 := by
  simp only [gval]; push_cast; linear_combination (1 / 16 - φ / 16) * phi_sq

lemma const_norm : (φ ^ 2 / 2) ^ 2 * gval (20, -12) = 1 := by
  simp only [gval]; push_cast; linear_combination (-3 * φ ^ 3 + 2 * φ ^ 2 - φ + 1) * phi_sq

/-! ### The readable coordinates as values of `ℤ[φ]` -/

/-- A coordinate of a corner of the White Queen, from its value in `W`. -/
noncomputable def cR (c : G) : ℝ := φ ^ 2 / 2 * gval c

lemma cR_neg (c : G) : cR (-c) = -cR c := by simp only [cR, gval_neg]; ring

lemma cR_one : cR (4, -2) = 1 := by
  simp only [cR, gval]; push_cast; linear_combination (1 - φ) * phi_sq
lemma cR_half : cR (2, -1) = 1 / 2 := by
  simp only [cR, gval]; push_cast; linear_combination (1 / 2 - φ / 2) * phi_sq
lemma cR_phi : cR (-1, 1) = φ / 2 := by
  simp only [cR, gval]; push_cast; linear_combination (φ / 2) * phi_sq
lemma cR_iphi : cR (-3, 2) = 1 / (2 * φ) := by
  rw [show 1 / (2 * φ) = (1 / φ) / 2 by rw [div_div, mul_comm], inv_phi]
  simp only [cR, gval]; push_cast; linear_combination (φ - 1 / 2) * phi_sq
lemma cR_zero : cR (0, 0) = 0 := by simp [cR, gval]

/-- Orderings and sign changes, on any type with a negation. -/
def signedPermG {n : ℕ} {A : Type*} [Neg A] (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (z : Fin n → A) :
    Fin n → A :=
  fun i => if ε i then -z (σ i) else z (σ i)

lemma signedPerm_comp {n : ℕ} {A : Type*} [Neg A] (f : A → ℝ) (hf : ∀ a, f (-a) = -f a)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (z : Fin n → A) :
    signedPerm σ ε (fun i => f (z i)) = fun i => f (signedPermG σ ε z i) := by
  funext i; simp only [signedPerm, signedPermG]; split_ifs <;> simp [hf]

/-- A vector of `ℤ[φ]⁴` as a record `Q8`. -/
def toQ8 (z : Fin 4 → G) : Q8 := ⟨(z 0).1, (z 0).2, (z 1).1, (z 1).2, (z 2).1, (z 2).2, (z 3).1, (z 3).2⟩

lemma vec_toQ8 (z : Fin 4 → G) : vec (toQ8 z) = fun i => gval (z i) := by
  funext i; fin_cases i <;> rfl

/-- A vector of `ℤ[φ]⁴` as a record, reflected by `τ`. -/
def toQ8τ (z : Fin 4 → G) : Q8 := toQ8 fun i => z (τ i)

lemma cornerR_toQ8 (z : Fin 4 → G) : cornerR (toQ8τ z) = fun i => cR (z i) := by
  funext i; simp only [cornerR, toQ8τ, vecM, vec_toQ8, Pi.smul_apply, smul_eq_mul, cR, τ_τ]

/-- The three generating corners, in `W`'s coordinates. -/
def zA : Fin 4 → G := ![(4, -2), (0, 0), (0, 0), (0, 0)]
def zB : Fin 4 → G := ![(2, -1), (2, -1), (2, -1), (2, -1)]
def zC : Fin 4 → G := ![(-1, 1), (2, -1), (-3, 2), (0, 0)]

lemma zA_R : (![1, 0, 0, 0] : R4) = fun i => cR (zA i) := by
  funext i; fin_cases i <;> simp [zA, cR_one, cR_zero]
lemma zB_R : (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : R4) = fun i => cR (zB i) := by
  funext i; fin_cases i <;> simp [zB, cR_half]
lemma zC_R : (![φ / 2, 1 / 2, 1 / (2 * φ), 0] : R4) = fun i => cR (zC i) := by
  funext i; fin_cases i <;> simp [zC, cR_phi, cR_half, cR_iphi, cR_zero]

theorem genA_mem : ∀ σ : Equiv.Perm (Fin 4), ∀ ε : Fin 4 → Bool, toQ8τ (signedPermG σ ε zA) ∈ W := by
  decide +kernel
theorem genB_mem : ∀ ε : Fin 4 → Bool, toQ8τ (signedPermG 1 ε zB) ∈ W := by decide +kernel
theorem genC_mem : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 → ∀ ε : Fin 4 → Bool,
    toQ8τ (signedPermG σ ε zC) ∈ W := by decide +kernel
set_option maxHeartbeats 10000000 in
theorem W_gen : ∀ w ∈ W, (∃ σ : Equiv.Perm (Fin 4), ∃ ε : Fin 4 → Bool, toQ8τ (signedPermG σ ε zA) = w) ∨
    (∃ ε : Fin 4 → Bool, toQ8τ (signedPermG 1 ε zB) = w) ∨
    (∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ ∃ ε : Fin 4 → Bool, toQ8τ (signedPermG σ ε zC) = w) := by
  refine Queens.Chunks.forall_mem_of_rows W _ 120 (by decide +kernel) ?_
  intro j hj; interval_cases j <;> decide +kernel


/-- **The readable White Queen is the image of the exact list `W`.** -/
theorem whiteQueen_eq : whiteQueen = (W.map cornerR).toFinset := by
  ext x
  simp only [whiteQueen, allOrderings, signChanges, evenOrderings, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true, Prod.exists,
    List.mem_toFinset, List.mem_map]
  rw [zA_R, zB_R, zC_R]
  simp only [signedPerm_comp cR cR_neg]
  constructor
  · rintro ((⟨σ, ε, rfl⟩ | ⟨ε, rfl⟩) | ⟨σ, ε, hσ, rfl⟩)
    · exact ⟨_, genA_mem σ ε, cornerR_toQ8 _⟩
    · exact ⟨_, genB_mem ε, cornerR_toQ8 _⟩
    · exact ⟨_, genC_mem σ hσ ε, cornerR_toQ8 _⟩
  · rintro ⟨w, hw, rfl⟩
    rcases W_gen w hw with ⟨σ, ε, rfl⟩ | ⟨ε, rfl⟩ | ⟨σ, hσ, ε, rfl⟩
    · exact Or.inl (Or.inl ⟨σ, ε, (cornerR_toQ8 _).symm⟩)
    · exact Or.inl (Or.inr ⟨ε, (cornerR_toQ8 _).symm⟩)
    · exact Or.inr ⟨σ, ε, hσ, (cornerR_toQ8 _).symm⟩

/-! ### The model dodecahedron -/

/-- The point of 3-space of a record of `dod` (whose fourth coordinate is 0). -/
noncomputable def dodR (q : Q8) : R3 := fun i => gval (q.c (Fin.castSucc i))

/-- A vector of `ℤ[φ]³` as a record `Q8` with fourth coordinate 0. -/
def toQ8₃ (z : Fin 3 → G) : Q8 := ⟨(z 0).1, (z 0).2, (z 1).1, (z 1).2, (z 2).1, (z 2).2, 0, 0⟩

lemma dodR_toQ8₃ (z : Fin 3 → G) : dodR (toQ8₃ z) = fun i => gval (z i) := by
  funext i; fin_cases i <;> rfl

def zD : Fin 3 → G := ![(1, 0), (1, 0), (1, 0)]
def zE : Fin 3 → G := ![(0, 0), (-1, 1), (0, 1)]

lemma zD_R : (![1, 1, 1] : R3) = fun i => gval (zD i) := by
  funext i; fin_cases i <;> simp [zD, gval]
lemma zE_R : (![0, 1 / φ, φ] : R3) = fun i => gval (zE i) := by
  rw [inv_phi]; funext i; fin_cases i <;> simp [zE, gval] <;> ring

theorem genD_mem : ∀ ε : Fin 3 → Bool, toQ8₃ (signedPermG 1 ε zD) ∈ dod := by decide +kernel
theorem genE_mem : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → ∀ ε : Fin 3 → Bool,
    toQ8₃ (signedPermG σ ε zE) ∈ dod := by decide +kernel
theorem dod_gen : ∀ q ∈ dod, (∃ ε : Fin 3 → Bool, toQ8₃ (signedPermG 1 ε zD) = q) ∨
    (∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧ ∃ ε : Fin 3 → Bool, toQ8₃ (signedPermG σ ε zE) = q) := by
  decide +kernel

/-- **The readable model dodecahedron is the image of the exact list `dod`.** -/
theorem dodecahedron_eq : dodecahedron = (dod.map dodR).toFinset := by
  ext x
  simp only [dodecahedron, signChanges, evenOrderings, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true, Prod.exists,
    List.mem_toFinset, List.mem_map]
  rw [zD_R, zE_R]
  simp only [signedPerm_comp gval gval_neg]
  constructor
  · rintro (⟨ε, rfl⟩ | ⟨σ, ε, hσ, rfl⟩)
    · exact ⟨_, genD_mem ε, dodR_toQ8₃ _⟩
    · exact ⟨_, genE_mem σ hσ ε, dodR_toQ8₃ _⟩
  · rintro ⟨q, hq, rfl⟩
    rcases dod_gen q hq with ⟨ε, rfl⟩ | ⟨σ, hσ, ε, rfl⟩
    · exact Or.inl ⟨ε, (dodR_toQ8₃ _).symm⟩
    · exact Or.inr ⟨σ, ε, hσ, (dodR_toQ8₃ _).symm⟩

end Queens.Proof
