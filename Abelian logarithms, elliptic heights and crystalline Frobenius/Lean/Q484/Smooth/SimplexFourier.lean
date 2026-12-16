import Q484.Stopping.Fourier

namespace Q484.Smooth
open Q484.Stopping

variable {G K : Type*} [Group G] [Fintype G] [Field K]
    (τ : K →+* ℂ) (χ : G → G →* Kˣ)

noncomputable def simplexP : Matrix G G ℂ :=
  Matrix.of fun i j => τ (χ j i : K)

noncomputable def simplexQ : Matrix G G ℂ :=
  Matrix.of fun i j => τ ((Fintype.card G : K)⁻¹ * (χ i j : K)⁻¹)

theorem simplexP_norm (i j : G) : ‖simplexP τ χ i j‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Fintype.card_ne_zero (α := G))).mp
  rw [simplexP, Matrix.of_apply, ← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
    ← map_pow, pow_card_eq_one, map_one, Units.val_one, map_one, norm_one, one_pow]

theorem simplexQ_norm (i j : G) : ‖simplexQ τ χ i j‖ ≤ 1 := by
  have h : ‖τ (χ i j : K)‖ = 1 := simplexP_norm τ χ j i
  rw [simplexQ, Matrix.of_apply, map_mul, map_inv₀, map_natCast, map_inv₀,
    norm_mul, norm_inv, Complex.norm_natCast, norm_inv, h, inv_one, mul_one]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast
    (Nat.succ_le_of_lt (Fintype.card_pos (α := G))))

theorem simplexFourier [CharZero K] [DecidableEq G] (hχ : Function.Injective χ) :
    simplexQ τ χ * simplexP τ χ = 1 ∧ (∀ i j, ‖simplexP τ χ i j‖ ≤ 1) ∧
      ∀ i j, ‖simplexQ τ χ i j‖ ≤ 1 := by
  refine ⟨?_, fun i j => (simplexP_norm τ χ i j).le, simplexQ_norm τ χ⟩
  ext i j
  simp only [Matrix.mul_apply, simplexP, simplexQ, Matrix.of_apply, ← map_mul, ← map_sum,
    mul_assoc, ← Finset.mul_sum, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hn]
  · rw [fourierJet_orthogonality (χ i) (χ j) (hχ.ne h)]
    simp [h]

end Q484.Smooth
