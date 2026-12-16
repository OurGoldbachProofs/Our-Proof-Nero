import Q484.HeightGrid.HParameter

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid

variable {K : Type*} [NormedField K] [CharZero K]
set_option maxHeartbeats 3000000

private theorem curveBoxRDerivative (g₂ g₃ : K) (q r : PowerSeries K)
    (hq : q ≠ 0) (he : q^3 = (4 - C g₂*q^2 - C g₃*q^3)*r^2)
    (hdq : derivative q*r = -q^2) :
    2*q^2*derivative r = -(12 - C g₂*q^2)*r^2 := by
  have h4 : derivative (4 : PowerSeries K) = 0 := by
    rw [show (4 : PowerSeries K) = 1+1+1+1 by ring]
    simp only [map_add,derivative_one,add_zero]
  have h := congrArg derivative he
  simp only [show ∀ a : PowerSeries K, a^3 = a^2*a from fun a => pow_succ a 2,
    pow_two,map_sub,h4,Derivation.leibniz,derivative_C,smul_eq_mul] at h
  apply mul_left_cancel₀ hq
  linear_combination -r * h +
    (3*q^2 + (2*C g₂*q + 3*C g₃*q^2)*r^2) * hdq + (2*derivative r-3*q) * he

theorem curveBoxHParameter (g₂ g₃ : K) (X₀ Y₀ : PowerSeries K)
    (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1)
    (curve : 4*Y₀^2 = 4*X₀^3 - C g₂*X^4*X₀ - C g₃*X^6)
    (ode : X * derivative X₀ = 2*X₀ - 2*Y₀) :
    let q := hQInv X₀
    let r := hRInv Y₀
    let s := hParameter X₀ Y₀
    q ≠ 0 ∧ r ≠ 0 ∧ q^3 = (4 - C g₂*q^2 - C g₃*q^3)*r^2 ∧
    derivative q*r = -q^2 ∧ 2*q^2*derivative r = -(12 - C g₂*q^2)*r^2 ∧
    s*q = -(2*r) := by
  intro q r s
  obtain ⟨hs,hq,hr⟩ := hParameter_identities hx hy
  change s * Y₀ = X * X₀ at hs
  change q * X₀ = X^2 at hq
  change r * Y₀ = C (-(2 : K)⁻¹) * X^3 at hr
  have h2 : (2 : PowerSeries K) * C (-(2 : K)⁻¹) = -1 := by
    rw [show (2 : PowerSeries K) = C (2 : K) by rw [show (2 : K) = 1+1 by ring,map_add,map_one] <;> ring,← map_mul]
    exact (congrArg (C : K →+* PowerSeries K)
      (show (2 : K) * (-(2 : K)⁻¹) = -1 by rw [mul_neg,mul_inv_cancel₀ (by norm_num)])).trans (by simp)
  have hr' : -(2*r) * Y₀ = X^3 := by
    rw [neg_mul,mul_assoc,hr,← mul_assoc,h2,neg_one_mul,neg_neg]
  have nq : q ≠ 0 := by
    intro h
    exact pow_ne_zero 2 PowerSeries.X_ne_zero (hq.symm.trans (by rw [h,zero_mul]))
  have nr : r ≠ 0 := by
    intro h
    exact pow_ne_zero 3 PowerSeries.X_ne_zero (hr'.symm.trans (by rw [h,mul_zero,neg_zero,zero_mul]))
  have ny : Y₀ ≠ 0 := fun h => one_ne_zero (hy.symm.trans (by rw [h,map_zero]))
  have nx : X₀ ≠ 0 := fun h => one_ne_zero (hx.symm.trans (by rw [h,map_zero]))
  have he : q^3 = (4 - C g₂*q^2 - C g₃*q^3)*r^2 := by
    apply mul_right_cancel₀ (show (4 : PowerSeries K)*Y₀^2 ≠ 0 from
      mul_ne_zero (by
        intro h
        rw [show (4 : PowerSeries K) = 1+1+1+1 by ring] at h
        have hh := congrArg (constantCoeff (R := K)) h
        simp only [map_add,map_one,map_zero] at hh
        norm_num at hh) (pow_ne_zero 2 ny))
    calc
      q^3 * (4*Y₀^2) = (4 - C g₂*q^2 - C g₃*q^3) * (q*X₀)^3 := by
        rw [curve,show (X : PowerSeries K)^4 = (q*X₀)^2 by rw [hq]; ring,
          show (X : PowerSeries K)^6 = (q*X₀)^3 by rw [hq]; ring]
        ring
      _ = (4 - C g₂*q^2 - C g₃*q^3) * (-(2*r)*Y₀)^2 := by rw [hq,hr']; ring
      _ = _ := by ring
  have hdq : derivative q*r = -q^2 := by
    have h := congrArg derivative hq
    rw [pow_two,Derivation.leibniz,Derivation.leibniz,derivative_X] at h
    simp only [smul_eq_mul] at h
    have hd : X * X₀ * derivative q = 2*q*Y₀ := by
      linear_combination X * h - q * ode - 2 * hq
    apply mul_left_cancel₀ (mul_ne_zero PowerSeries.X_ne_zero nx)
    linear_combination r * hd - q * hr' + X * q * hq
  refine ⟨nq,nr,he,hdq,curveBoxRDerivative g₂ g₃ q r nq he hdq,?_⟩
  apply mul_right_cancel₀ ny
  linear_combination q * hs + X * hq - hr'

end Q484.JointCrystal




