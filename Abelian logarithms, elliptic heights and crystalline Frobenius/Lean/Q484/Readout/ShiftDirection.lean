import Q484.Readout.CharacterJet

namespace Q484.Readout
open Matrix
noncomputable section

variable {F V : Type} [Fintype F] [AddCommGroup V] [Module ℂ V] {n l : ℕ}

def shiftForms (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (b : F → ℤ) (j : Option (Fin n)) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ w, (b w : ℂ) • forms w j

def shiftFreq (m : F → Option (Fin n) → Fin n → ℤ) (b : F → ℤ)
    (j : Option (Fin n)) (k : Fin n) : ℤ :=
  ∑ w, b w * m w j k

def shiftMark (a₀ : F → ℤ) (b : F → ℤ) : ℤ := ∑ w, b w * a₀ w

def shiftDelta (δ : F → ℂ) (b : F → ℤ) : ℂ := ∑ w, (b w : ℂ) * δ w

def shiftDirection (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (δ : F → ℂ) (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l) :
    Matrix (Fin l) F ℂ :=
  Matrix.of fun j w => characterDirection (forms w) (δ w) i (fun a => e a) (Pi.single j 1)

theorem shiftForms_per (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (m : F → Option (Fin n) → Fin n → ℤ)
    (hper : ∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) (b : F → ℤ) :
    ∀ j y, shiftForms forms b j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, (shiftFreq m b j k : ℂ) * y k := by
  intro j y
  simp only [shiftForms, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hper,
    shiftFreq, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring

theorem shiftForms_mark (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (a₀ : F → ℤ) (δ : F → ℂ)
    (hmark : ∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w)
    (b : F → ℤ) :
    shiftForms forms b none (t mark) = 2 * Real.pi * Complex.I * shiftMark a₀ b + shiftDelta δ b := by
  simp only [shiftForms, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hmark,
    shiftMark, shiftDelta, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem shiftDirection_mulVec (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (δ : F → ℂ) (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l) (b : F → ℤ) :
    shiftDirection forms δ i e *ᵥ (fun w => (b w : ℂ)) =
      fun j => characterDirection (shiftForms forms b) (shiftDelta δ b) i
        (fun a => e a) (Pi.single j 1) := by
  funext j
  simp only [shiftDirection, Matrix.mulVec, dotProduct, Matrix.of_apply, characterDirection,
    LinearMap.coe_mk, AddHom.coe_mk, shiftForms, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, shiftDelta, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun w _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => mul_comm _ _

variable (f : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))

def shiftBaseMark (w : Fin l) : ℤ :=
  if f w = .inl () then 1 else 0

def shiftBaseFreq (w : Fin l) (j : Option (Fin n)) (k : Fin n) : ℤ :=
  if f w = .inr (j,k) then 1 else 0

theorem shiftMark_base (b : Fin l → ℤ) :
    shiftMark (shiftBaseMark f) b = b (f.symm (.inl ())) := by
  simp [shiftMark, shiftBaseMark, Equiv.apply_eq_iff_eq_symm_apply, mul_ite]

theorem shiftFreq_base (b : Fin l → ℤ) (j : Option (Fin n)) (k : Fin n) :
    shiftFreq (shiftBaseFreq f) b j k = b (f.symm (.inr (j,k))) := by
  simp [shiftFreq, shiftBaseFreq, Equiv.apply_eq_iff_eq_symm_apply, mul_ite]

theorem shiftBase_per (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (forms : Fin l → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (hp : ∀ w j (y : Fin n → ℂ), forms w j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, if f w = .inr (j,k) then y k else 0) :
    ∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ k, (shiftBaseFreq f w j k : ℂ) * y k := by
  intro w j y
  rw [hp]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : f w = .inr (j,k) <;> simp [shiftBaseFreq, h]

theorem shiftBase_mark (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (forms : Fin l → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ) (δ : Fin l → ℂ)
    (hm : ∀ w, forms w none (t mark) =
      (if f w = .inl () then 2 * Real.pi * Complex.I else 0) + δ w) :
    ∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * shiftBaseMark f w + δ w := by
  intro w
  rw [hm]
  by_cases h : f w = .inl () <;> simp [shiftBaseMark, h]

end
end Q484.Readout
