import Q484.MovingCompare.Build

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real
open scoped Classical

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]

theorem GridInput.hchain {τ : K →ₐ[ℚ] ℂ} {s d u : ℕ}
    {base : Entry s d → K} {W : ℝ} (grid : GridInput τ base u W) (t : ℕ) :
    Real.sqrt (Fintype.card (ChainEntries s d t)) ≤ (2 : ℝ)^((u : ℝ)*t) := by
  have h := (Real.sqrt_le_iff.mp grid.count).2
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  change ((Fintype.card (Fin t → Entry s d) : ℕ) : ℝ) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul, Nat.mul_comm t 2, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h t

theorem digit_hb (event : (K ≃ₐ[F] K) → Prop) {u : ℕ}
    (hK : Module.finrank ℚ K ≤ 2^u) :
    (Fintype.card (↥(badSet event) × Bool) : ℝ) ≤ (2 : ℝ)^((u : ℝ)+1) := by
  have h := Finset.card_le_univ (badSet event)
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at h
  have hf : Module.finrank F K ≤ Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ F K]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one]
  exact_mod_cast Nat.mul_le_mul_right 2 (h.trans (hf.trans hK))

theorem digit_hR {W : ℝ} (hw : 0 ≤ W) :
    (2 : ℝ)^W + 1 ≤ (2 : ℝ)^(W+1) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_two]
  exact add_le_add le_rfl (Real.one_le_rpow (by norm_num) hw)

end Q484.MovingCompare
