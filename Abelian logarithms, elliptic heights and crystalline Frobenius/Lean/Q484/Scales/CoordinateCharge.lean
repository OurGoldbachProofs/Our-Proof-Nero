import Mathlib

namespace Q484.Scales

theorem coordinate_charge {U waveCard n X err fee : ℕ}
    (hu : 1024 ≤ U) (hw : waveCard ≤ 2*U^2403) (hn : n ≤ U)
    (he : err ≤ X/U^4000) (hf : fee ≤ X/U^4000) :
    waveCard*n*err ≤ X/(4*U^500) ∧ waveCard*n*fee ≤ X/(8*U^500) := by
  have h1 : 1 ≤ U := by omega
  have bound (c a : ℕ) (hc : 0 < c) (hc' : c ≤ 8) (ha : a ≤ X/U^4000) :
      waveCard*n*a ≤ X/(c*U^500) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < c*U^500)).mpr
    have h : waveCard*n*(c*U^500) ≤ U^4000 := by
      calc
        _ ≤ 2*U^2403*U*(c*U^500) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hw hn)
        _ = (2*c)*(U^2403*U*U^500) := by ac_rfl
        _ ≤ U*(U^2403*U*U^500) := Nat.mul_le_mul_right _ (by omega)
        _ = U^(2403+1+500+1) := by
          rw [pow_succ' U (2403+1+500), pow_add U (2403+1) 500, pow_succ U 2403]
        _ ≤ _ := Nat.pow_le_pow_right h1 (by decide)
    rw [mul_comm (waveCard*n) a, mul_assoc]
    exact (Nat.mul_le_mul_left a h).trans
      ((Nat.le_div_iff_mul_le (by positivity : 0 < U^4000)).mp ha)
  exact ⟨bound 4 err (by decide) (by decide) he, bound 8 fee (by decide) (by decide) hf⟩

theorem coordinate_charge_real {U waveCard n X err fee : ℕ} {R : ℝ}
    (hw : (waveCard : ℝ) ≤ 2*R) (hn : n ≤ U)
    (hr : 16*(U : ℝ)^501 ≤ R) (h1 : 1 ≤ R)
    (he : (err : ℝ)*R^3 ≤ X) (hf : (fee : ℝ)*R^3 ≤ X) :
    waveCard*n*err ≤ X/(4*U^500) ∧ waveCard*n*fee ≤ X/(8*U^500) := by
  by_cases hu : U = 0
  · have hn0 : n = 0 := by omega
    simp [hn0]
  have hR : 0 ≤ R := zero_le_one.trans h1
  have bound (c a : ℕ) (hc : 0 < c) (hc' : c ≤ 8) (ha : (a : ℝ)*R^3 ≤ X) :
      waveCard*n*a ≤ X/(c*U^500) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < c*U^500)).mpr
    have hnr : (n : ℝ) ≤ U := by exact_mod_cast hn
    have hcr : (c : ℝ) ≤ 8 := by exact_mod_cast hc'
    have h : (waveCard : ℝ)*n*a*(c*(U : ℝ)^500) ≤ X := by
      calc
        _ ≤ 2*R*U*a*(8*(U : ℝ)^500) := by gcongr
        _ = (a : ℝ)*R*(16*(U : ℝ)^501) := by rw [pow_succ (U : ℝ) 500]; ring
        _ ≤ (a : ℝ)*R*R := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (a : ℝ)*R^2 := by ring
        _ ≤ (a : ℝ)*R^3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (by decide)) (by positivity)
        _ ≤ _ := ha
    exact_mod_cast h
  exact ⟨bound 4 err (by decide) (by decide) he, bound 8 fee (by decide) (by decide) hf⟩

end Q484.Scales
