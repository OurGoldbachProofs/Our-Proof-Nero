import Q484.JointCrystal.CurveBoxSlopeLimit
import Q484.JointCrystal.CurveBoxSlopeLine

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal
set_option maxHeartbeats 2000000

theorem curveBoxRigidConstant {K α : Type*} [NormedField K] {l : Filter α} [l.NeBot]
    (c s f : α → K) (q d : K) (hq : q ≠ 0)
    (hs : ∀ᶠ t in l, s t ≠ 0) (hc : Tendsto (fun t => c t / s t) l (𝓝 q⁻¹))
    (hf : Tendsto (fun t => s t * f t) l (𝓝 (-1)))
    (hd : ∀ᶠ t in l, c t * f t = d) : d = -q⁻¹ := by
  have lim := hc.mul hf
  rw [mul_neg_one] at lim
  refine tendsto_nhds_unique (show Tendsto (fun _ : α => d) l (𝓝 d) from tendsto_const_nhds) ?_
  apply lim.congr'
  filter_upwards [hs,hd] with t h e
  change c t / s t * (s t * f t) = d
  rw [← mul_assoc,div_mul_cancel₀ _ h,e]

theorem curveBoxRigidFactor {K α : Type*} [NormedField K] [CharZero K] [DecidableEq K]
    {l : Filter α} [l.NeBot] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : α → W.Point) (ht : ∀ᶠ t in l, T t ≠ 0)
    (hx : ∀ᶠ t in l, affineCoords W (T t) false ≠ 0)
    (hy : ∀ᶠ t in l, 2 * affineCoords W (T t) true ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) l (𝓝 0))
    (hry : Tendsto (fun t => (2 * affineCoords W (T t) true)⁻¹) l (𝓝 0))
    (N : ℕ) (P U Q : W.Point) (hP : N • P = 0) (hU : N • U = 0) (hQ : N • Q ≠ 0)
    (hp : P ≠ 0) (hu : U ≠ 0) (ne : P ≠ U) (neg : P ≠ -U)
    (c : W.Point → K) (q : K) (hq : q ≠ 0)
    (hc : Tendsto (fun t => c (T t) /
      (-2 * affineCoords W (T t) false / (2 * affineCoords W (T t) true))) l (𝓝 q⁻¹))
    (hd : ∀ᶠ t in l, c (T t) * (curveBoxSlope W U Q + curveBoxSlope W (U+Q) (T t)) =
      c P * (curveBoxSlope W U Q + curveBoxSlope W (U+Q) P)) :
    c P = (-q * (curveBoxSlope W P U + curveBoxSlope W (P+U) Q))⁻¹ := by
  have hf := curveBoxSlopePointLimit W h₁ h₂ h₃ T ht hx hy hqx hry U Q
  have eq := curveBoxRigidConstant _ _ _ q _ hq (by
    filter_upwards [hx,hy] with t a b
    exact div_ne_zero (mul_ne_zero (by norm_num) a) b) hc hf hd
  have coc := curveBoxSlopeCocycle W h₁ h₂ h₃ N U P Q hU hP hQ hu hp ne.symm
    (fun e => neg (by rw [e,neg_neg]))
  rw [curveBoxSlope_comm W P (U+Q),curveBoxSlope_comm W U P,add_comm U P] at coc
  rw [coc] at eq
  apply eq_inv_of_mul_eq_one_left
  first | rw [mul_left_comm,eq,neg_mul_neg,mul_inv_cancel₀ hq] | rw [mul_comm, mul_left_comm,eq,neg_mul_neg,mul_inv_cancel₀ hq]

end Q484.JointCrystal

