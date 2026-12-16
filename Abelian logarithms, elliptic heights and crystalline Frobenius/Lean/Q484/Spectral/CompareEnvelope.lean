import Q484.Spectral.ATG

namespace Q484.Spectral

open Real

/-- Transfer the comparison before weakening the coefficient of P Z.
The two envelope bounds are in opposite directions. -/
theorem compareEnvelope {ι : Type*} [Fintype ι] (Y : ι → ℝ)
    (P Q : (ι → ℝ) → ℝ) (diam Δ : ℝ)
    (hY : Q Y ≤ P Y) (hZ : ∀ Z, Z ≠ 0 → P Z ≤ Q Z) (hd : diam ≤ Δ)
    (atg : ∀ (Z W : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
      (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
      (∀ i, ∃ n : ℤ, W i = 2 ^ q * (n : ℝ)) →
      let ρ := log (1 + 3 * (frob (Y - Z - W) / frob Y)) / log 2 +
        (b : ℝ) / (b + (q : ℝ))
      ρ < 1 → (1 - ρ) * (P Y - P Z) ≤
        ρ * (diam * (log (Fintype.card ι) / log 2)) + Δ * (log 3 / log 2)) :
    ∀ (Z W : ι → ℝ) (b q : ℕ), 0 < q → Z ≠ 0 →
      (∀ i, ∃ n : ℤ, Z i = (n : ℝ) / 2 ^ b) →
      (∀ i, ∃ n : ℤ, W i = 2 ^ q * (n : ℝ)) →
      let ρ := log (1 + 3 * (frob (Y - Z - W) / frob Y)) / log 2 +
        (b : ℝ) / (b + (q : ℝ))
      ρ < 1 → (1 - ρ) * (Q Y - Q Z) ≤
        ρ * (Δ * (log (Fintype.card ι) / log 2)) + Δ * (log 3 / log 2) := by
  intro Z W b q hq hz hz₂ hw ρ hρ
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hr : 0 ≤ ρ := by
    have hratio : 0 ≤ frob (Y - Z - W) / frob Y :=
      div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    exact add_nonneg (div_nonneg (log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) hratio))) hlog) (by positivity)
  have hcard : 0 ≤ log (Fintype.card ι) / log 2 := by
    by_cases h : Fintype.card ι = 0
    · simp [h]
    · exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)) hlog
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hY (hZ Z hz))
    (sub_nonneg.mpr hρ.le)).trans ((atg Z W b q hq hz hz₂ hw hρ).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hd hcard) hr) _))

end Q484.Spectral
