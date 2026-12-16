import Q484.HeightGrid.HChart

namespace Q484.HeightGrid
open Q484.Signed PowerSeries
noncomputable section
variable {K : Type*} [NormedField K] [CharZero K]
    {E : WeierstrassCurve K} {v : PowerSeries K}

theorem hChart_relations (d : SigmaFormalChart E v) {X₀ Y₀ : PowerSeries K}
    (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1)
    (hX : X₀*d.w = X^2*d.t) (hY : Y₀*d.w = X^3) :
    let q := hQInv X₀
    let r := hRInv Y₀
    q ≠ 0 ∧ r ≠ 0 ∧ q*d.t = d.w ∧ 2*r = -d.w ∧ d.t*q = -(2*r) ∧
    ∀ x y : K, hUnit (C y*r) (C x*q) * (1-C x*q) = -(1-C y*r) := by
  intro q r
  have hn : d.w ≠ 0 := by
    intro h
    rw [h,mul_zero] at hY
    exact (pow_ne_zero _ PowerSeries.X_ne_zero) hY.symm
  have hq : q*d.t = d.w := by
    apply mul_left_cancel₀ (show X₀ ≠ 0 by intro h; simp [h] at hx)
    rw [← mul_assoc, mul_comm X₀ q, (hParameter_identities hx hy).2.1, hX]
  have hr : 2*r = -d.w := by
    apply mul_right_cancel₀ (show Y₀ ≠ 0 by intro h; simp [h] at hy)
    rw [mul_assoc, (hParameter_identities hx hy).2.2, neg_mul, mul_comm d.w, hY, ← mul_assoc]
    have he : (2 : PowerSeries K) * C (-(2 : K)⁻¹) = -1 := by
      rw [show (2 : PowerSeries K) = C (2 : K) by simp [map_ofNat], ← map_mul]
      exact (congrArg (C : K →+* PowerSeries K)
        (show (2 : K) * (-(2 : K)⁻¹) = -1 by rw [mul_neg,mul_inv_cancel₀ (by norm_num)])).trans (by simp)
    rw [he, neg_one_mul]
  refine ⟨left_ne_zero_of_mul (show q*d.t ≠ 0 by rwa [hq]),
    right_ne_zero_of_mul (show 2*r ≠ 0 by rw [hr]; exact neg_ne_zero.mpr hn),
    hq,hr,by rw [mul_comm, hq, hr, neg_neg],?_⟩
  intro x y
  have h : constantCoeff (1-C x*q) ≠ 0 := by simp [q]
  rw [hUnit, neg_mul, mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]

end
end Q484.HeightGrid
