import Q484.HeightGrid.HParameter

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
noncomputable section

variable {K : Type*} [NormedField K] {X₀ Y₀ : PowerSeries K} {B : ℝ}

private theorem curveBoxLinearCoeff (c : K) (hc : ‖c‖ ≤ B) (hB : 0 ≤ B) (n : ℕ) :
    ‖coeff n (C c * X)‖ ≤ B^n := by
  rw [coeff_C_mul]
  by_cases h : n = 1
  · simpa [h] using hc
  simpa [coeff_X, h, Ne.symm h] using pow_nonneg hB n

theorem curveBoxHUnit_identity (x y : K) (X₀ Y₀ : PowerSeries K) :
    hUnit (C y * hRInv Y₀) (C x * hQInv X₀) * (1 - C x * hQInv X₀) =
      -(1 - C y * hRInv Y₀) := by
  have h : constantCoeff (1 - C x * hQInv X₀) ≠ 0 := by simp
  rw [hUnit, neg_mul, mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]

theorem curveBoxHUnit [IsUltrametricDist K] (x y : K)
    (hx : constantCoeff X₀ = 1) (hy : constantCoeff Y₀ = 1)
    (hB : 1 ≤ B) (h₂ : ‖(2 : K)⁻¹‖ ≤ B)
    (hX : ∀ n, ‖coeff n X₀‖ ≤ B^n) (hY : ∀ n, ‖coeff n Y₀‖ ≤ B^n)
    (hpx : ‖x‖ ≤ B) (hpy : ‖y‖ ≤ B) :
    let U := X₀ * Y₀⁻¹
    let a := hUnit (C y * hRInv Y₀) (C x * hQInv X₀)
    constantCoeff U = 1 ∧ constantCoeff a = -1 ∧
    (∀ n, ‖coeff n U‖ ≤ B^n) ∧ (∀ n, ‖coeff n a‖ ≤ B^n) ∧
    a * (1 - C x * hQInv X₀) = -(1 - C y * hRInv Y₀) := by
  intro U a
  have hb := zero_le_one.trans hB
  have ht : ∀ n, ‖coeff n (X : PowerSeries K)‖ ≤ B^n := by
    simpa using curveBoxLinearCoeff (1 : K) (by simpa using hB) hb
  have hq : ∀ n, ‖coeff n (C x * hQInv X₀)‖ ≤ B^n := by
    have he : C x * hQInv X₀ = (C x * X) * (X * X₀⁻¹) := by unfold hQInv; ring
    rw [he]
    exact hSeries_mul_bound (curveBoxLinearCoeff x hpx hb)
      (hSeries_mul_bound ht (hSeries_inv_bound hx hX hb) hb) hb
  have hr : ∀ n, ‖coeff n (C y * hRInv Y₀)‖ ≤ B^n := by
    have he : C y * hRInv Y₀ =
        (C y * X) * ((C (-(2 : K)⁻¹) * X) * (X * Y₀⁻¹)) := by unfold hRInv; ring
    rw [he]
    exact hSeries_mul_bound (curveBoxLinearCoeff y hpy hb)
      (hSeries_mul_bound (curveBoxLinearCoeff _ (by rw [norm_neg]; exact h₂) hb)
        (hSeries_mul_bound ht (hSeries_inv_bound hy hY hb) hb) hb) hb
  have hq₀ : constantCoeff (C x * hQInv X₀) = 0 := by simp
  have hr₀ : constantCoeff (C y * hRInv Y₀) = 0 := by simp
  exact ⟨by simp [U,hx,hy], hUnit_zero hr₀ hq₀,
    hSeries_mul_bound hX (hSeries_inv_bound hy hY hb) hb,
    hCoeff_unit hr₀ hq₀ hb hr hq, curveBoxHUnit_identity x y X₀ Y₀⟩

end
end Q484.JointCrystal
