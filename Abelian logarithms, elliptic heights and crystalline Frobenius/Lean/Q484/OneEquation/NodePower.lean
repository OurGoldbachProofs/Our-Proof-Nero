import Mathlib

namespace Q484.OneEquation

open Filter MvPolynomial

variable {ι : Type*} [Fintype ι]

private theorem eventual_scalar_le_nat (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ (m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.le.trans (Nat.cast_le.mpr hm)

theorem polynomialBound {F : Type} [Field F] (f : MvPolynomial ι F) (σ : F →+* ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖eval₂Hom σ z f‖ ≤ (m : ℝ)^d := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, ?_⟩
    filter_upwards [eventual_scalar_le_nat ‖σ c‖] with m hm
    intro z _
    simpa using hm
  | add f g hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi, hj, eventual_scalar_le_nat 2] with m h₁ h₂ hm
    intro z hz
    have h : (1 : ℝ) ≤ m := by linarith
    rw [map_add, pow_succ]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (m : ℝ)^(max i j) + (m : ℝ)^(max i j) :=
        add_le_add ((h₁ z hz).trans (pow_le_pow_right₀ h (le_max_left i j)))
          ((h₂ z hz).trans (pow_le_pow_right₀ h (le_max_right i j)))
      _ ≤ _ := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  | mul_X f i hf =>
    obtain ⟨d, hd⟩ := hf
    refine ⟨d + D, ?_⟩
    filter_upwards [hd] with m hm
    intro z hz
    rw [map_mul, eval₂Hom_X', norm_mul, pow_add]
    exact mul_le_mul (hm z hz) ((norm_le_pi_norm z i).trans hz)
      (norm_nonneg _) (by positivity)

theorem nodePower {κ ι F : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Field F] (K : Matrix κ κ (MvPolynomial ι F)) (σ : F →+* ℂ) (k B : ℕ) :
    ∃ b : ℕ, B ≤ b ∧ ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m:ℝ)^B →
      ‖(K.map (eval₂Hom σ z)).det ^ k‖ ≤ (m:ℝ)^b := by
  obtain ⟨b, hb⟩ := polynomialBound (K.det ^ k) σ B
  refine ⟨max B b, le_max_left _ _, ?_⟩
  filter_upwards [hb, eventual_scalar_le_nat 1] with m h hm
  intro z hz
  have hdet : eval₂Hom σ z K.det = (K.map (eval₂Hom σ z)).det :=
    (eval₂Hom σ z).map_det K
  rw [← hdet, ← map_pow]
  exact (h z hz).trans (pow_le_pow_right₀ hm (le_max_right _ _))

#print axioms polynomialBound
#print axioms nodePower
end Q484.OneEquation

