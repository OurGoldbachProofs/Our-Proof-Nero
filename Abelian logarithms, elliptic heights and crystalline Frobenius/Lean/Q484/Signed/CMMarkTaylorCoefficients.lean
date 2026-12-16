import Mathlib

namespace Q484.Signed
open NumberField
variable {F : Type*} [Field F] [NumberField F]

noncomputable def cmMarkTaylorCoeff (d : ℕ → F) (x : F) (k h : ℕ) : F :=
  d (h+k) * x^h / ((h.factorial : F) * k.factorial)

theorem cm_mark_taylor_integral {base N c : ℕ} (d : ℕ → F) (x : F) (k h : ℕ)
    (hd : ∀ n, ∃ z : 𝓞 F, ((base^(n+c) : ℕ) : F) * d n = algebraMap (𝓞 F) F z)
    (hx : ∃ z : 𝓞 F, (N : F) * x = algebraMap (𝓞 F) F z) :
    ∃ z : 𝓞 F, ((base^(h+(k+c)) * h.factorial * k.factorial * N^h : ℕ) : F) *
      cmMarkTaylorCoeff d x k h = algebraMap (𝓞 F) F z := by
  obtain ⟨a,ha⟩ := hd (h+k)
  obtain ⟨b,hb⟩ := hx
  refine ⟨a * b^h, ?_⟩
  rw [map_mul, map_pow, ← ha, ← hb, cmMarkTaylorCoeff, ← Nat.add_assoc]
  have hf : (h.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  have kf : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp
  <;> ring

variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NormedField L]
  [CharZero L] [NormedAlgebra ℚ_[p] L]

private theorem cm_mark_factorial_norm (n : ℕ) :
    ‖(n.factorial : L)⁻¹‖ ≤ (p : ℝ) ^ n := by
  have he : ‖(n.factorial : L)‖ = ‖(n.factorial : ℚ_[p])‖ := by
    simpa only [map_natCast] using
      (norm_algebraMap' L (n.factorial : ℚ_[p]))
  rw [norm_inv, he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (padicValNat_factorial_le p n)

theorem cm_mark_taylor_norm (σ : F →+* L) (d : ℕ → F) (x : F) (k h : ℕ)
    {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : ∀ n, ‖σ (d n)‖ ≤ A * B^n)
    (hx : ‖σ x‖ * B * (p : ℝ) * R ≤ 1) :
    ‖σ (cmMarkTaylorCoeff d x k h)‖ * R^h ≤ A * (B * (p : ℝ))^k := by
  simp only [cmMarkTaylorCoeff, map_div₀, map_inv₀, map_mul, map_pow, map_natCast, div_eq_mul_inv,
    mul_inv_rev, norm_mul, norm_pow]
  calc
    _ ≤ A * B^(h+k) * ‖σ x‖^h * ((p : ℝ)^k * (p : ℝ)^h) * R^h := by
      gcongr
      · exact hd _
      · exact cm_mark_factorial_norm p k
      · exact cm_mark_factorial_norm p h
    _ = A * (B * (p : ℝ))^k * (‖σ x‖ * B * (p : ℝ) * R)^h := by
      simp only [pow_add, mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hx)

end Q484.Signed

