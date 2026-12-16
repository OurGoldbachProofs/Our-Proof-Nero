import Q484.JointCrystal.CurveBoxSlopeCocycle

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal
set_option maxHeartbeats 1800000

variable {K α : Type*} [NormedField K] [CharZero K] {l : Filter α}
    (X Y : α → K)
    (hX : ∀ᶠ t in l, X t ≠ 0) (hY : ∀ᶠ t in l, Y t ≠ 0)
    (hq : Tendsto (fun t => (X t)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun t => (Y t)⁻¹) l (𝓝 0))

include hX hY hq hr in
theorem curveBoxSlopeLimit (x y : K) :
    Tendsto (fun t => (-2 * X t / Y t) * ((y - Y t) / (2 * (x - X t)))) l (𝓝 (-1)) := by
  have num : Tendsto (fun t => y * (Y t)⁻¹ - 1) l (𝓝 (-1)) := by
    simpa using (hr.const_mul y).sub_const 1
  have den : Tendsto (fun t => 1 - x * (X t)⁻¹) l (𝓝 1) := by
    simpa using (hq.const_mul x).const_sub 1
  have lim := num.div den one_ne_zero
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [hX,hY] with t hx hy
  have a : y * (Y t)⁻¹ - 1 = (y - Y t) / Y t := by
    rw [sub_div,div_self hy,div_eq_mul_inv]
  have b : 1 - x * (X t)⁻¹ = (X t - x) / X t := by
    rw [sub_div,div_self hx,div_eq_mul_inv]
  simp only [Pi.div_apply,a,b]
  by_cases h : x = X t
  · simp [h]
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  <;> ring

include hX hY hq in
theorem curveBoxSlopeParameter (g₂ g₃ : K)
    (curve : ∀ᶠ t in l, Y t ^ 2 = 4 * X t ^ 3 - g₂ * X t - g₃) :
    Tendsto (fun t => -2 * X t / Y t) l (𝓝 0) := by
  have den : Tendsto (fun t => 4 - g₂ * ((X t)⁻¹)^2 - g₃ * ((X t)⁻¹)^3) l (𝓝 4) := by
    simpa using (((hq.pow 2).const_mul g₂).const_sub 4).sub ((hq.pow 3).const_mul g₃)
  have lim := (hq.const_mul 4).div den (by norm_num)
  rw [mul_zero,zero_div] at lim
  have sq : Tendsto (fun t => (-2 * X t / Y t)^2) l (𝓝 0) := by
    apply lim.congr'
    filter_upwards [hX,hY,curve] with t hx hy hc
    have eq : 4 - g₂ * ((X t)⁻¹)^2 - g₃ * ((X t)⁻¹)^3 = Y t ^ 2 / X t ^ 3 := by
      rw [hc]
      field_simp
    simp only [Pi.div_apply,eq]
    field_simp
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,norm_pow,Real.sqrt_sq (norm_nonneg _),norm_zero,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp sq.norm

include hX hY hq hr in
theorem curveBoxSlopeLimitAdd (g₂ g₃ : K)
    (curve : ∀ᶠ t in l, Y t ^ 2 = 4 * X t ^ 3 - g₂ * X t - g₃) (x y m : K) :
    Tendsto (fun t => (-2 * X t / Y t) * (m + (y - Y t) / (2 * (x - X t)))) l (𝓝 (-1)) := by
  have hs := curveBoxSlopeParameter X Y hX hY hq g₂ g₃ curve
  simpa only [mul_add,zero_mul,zero_add] using
    (hs.mul_const m).add (curveBoxSlopeLimit X Y hX hY hq hr x y)



theorem curveBoxSlopePointLimit [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : α → W.Point) (ht : ∀ᶠ t in l, T t ≠ 0)
    (hx : ∀ᶠ t in l, affineCoords W (T t) false ≠ 0)
    (hy : ∀ᶠ t in l, 2 * affineCoords W (T t) true ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) l (𝓝 0))
    (hry : Tendsto (fun t => (2 * affineCoords W (T t) true)⁻¹) l (𝓝 0))
    (P Q : W.Point) :
    Tendsto (fun t => (-2 * affineCoords W (T t) false / (2 * affineCoords W (T t) true)) *
      (curveBoxSlope W P Q + curveBoxSlope W (P+Q) (T t))) l (𝓝 (-1)) := by
  have lim := curveBoxSlopeLimitAdd (fun t => affineCoords W (T t) false)
    (fun t => 2 * affineCoords W (T t) true) hx hy hqx hry (-4*W.a₄) (-4*W.a₆)
    (ht.mono fun t h => curveBoxShortEqn W h₁ h₂ h₃ (T t) h)
    (affineCoords W (P+Q) false) (2 * affineCoords W (P+Q) true) (curveBoxSlope W P Q)
  simpa only [← mul_sub,mul_div_mul_left _ _ (show (2 : K) ≠ 0 by norm_num),curveBoxSlope]
    using lim

end Q484.JointCrystal



