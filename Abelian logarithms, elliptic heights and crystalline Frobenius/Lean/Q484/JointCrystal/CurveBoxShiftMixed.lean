import Q484.JointCrystal.CurveBoxMixedTangent

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
set_option maxHeartbeats 3800000

theorem curveBoxAtNeg.tangent {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (U T : W.Point) (hu : U ≠ 0) (neg : U ≠ -U)
    (sep : affineCoords W T false ≠ affineCoords W (U+U) false)
    (f : W.FunctionField) (d z : K)
    (he : f * algebraMap W.CoordinateRing W.FunctionField
        (YClass W (linePolynomial (affineCoords W U false) (affineCoords W U true) (curveBoxTangent W U))) =
      algebraMap K W.FunctionField d * algebraMap W.CoordinateRing W.FunctionField
        (XClass W (affineCoords W (U+U) false)))
    (atNeg : curveBoxAtNeg (W := W) f T z) :
    z * (curveBoxTangent W U + curveBoxSlope W (U+U) T) = -d := by
  obtain ⟨e,a,b,hf,hb,rfl⟩ := atNeg
  obtain ⟨_,_,hY⟩ := curveBoxTangentData W h₁ h₂ h₃ U hu neg
  have h := curveBoxFractionLine e f a b _ _ _ _ d he hf hb
  have rel : -(affineCoords W T true) -
      (curveBoxTangent W U * (affineCoords W T false - affineCoords W U false) +
      affineCoords W U true) =
      -(curveBoxTangent W U + curveBoxSlope W (U+U) T) *
        (affineCoords W T false - affineCoords W (U+U) false) := by
    have m : curveBoxSlope W (U+U) T * (affineCoords W T false - affineCoords W (U+U) false) =
        affineCoords W T true - affineCoords W (U+U) true := by
      rw [curveBoxSlope_comm,curveBoxSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr sep)]
    linear_combination m - hY / 2
  rw [rel,← mul_assoc] at h
  have h' := mul_right_cancel₀ (sub_ne_zero.mpr sep) h
  rw [mul_neg] at h'
  exact neg_eq_iff_eq_neg.mp h'

theorem curveBoxShiftMixed {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : K → W.Point) (ht : ∀ᶠ t in 𝓝[≠] (0 : K), T t ≠ 0)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : K), affineCoords W (T t) false ≠ 0)
    (hy : ∀ᶠ t in 𝓝[≠] (0 : K), 2 * affineCoords W (T t) true ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0))
    (hry : Tendsto (fun t => (2 * affineCoords W (T t) true)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0))
    (P U Q : W.Point) (hp : P ≠ 0) (hu : U ≠ 0) (hq₀ : Q ≠ 0)
    (pu : affineCoords W P false ≠ affineCoords W U false)
    (pq : affineCoords W P false ≠ affineCoords W Q false)
    (neg : U ≠ -Q)
    (sep : affineCoords W P false ≠ affineCoords W (U+Q) false)
    (sum : affineCoords W (P+U) false ≠ affineCoords W Q false)
    (c : W.Point → K) (q : K) (hq : q ≠ 0) (frame : CurveBoxRegularFrame U Q q T c) :
    c P * (-q * (curveBoxSlope W P U + curveBoxSlope W (P+U) Q)) = 1 := by
  by_cases ne : U = Q
  swap
  · exact curveBoxShiftRigid W h₁ h₂ h₃ T ht hx hy hqx hry P U Q hp hu hq₀ pu pq
      (trace_slope_coordinate W Q U hq₀ hu ne neg).symm sep sum c q hq frame
  subst Q
  obtain ⟨⟨e,law⟩,f,g,hg,hf,reg⟩ := frame
  have hc : Tendsto (fun t => c (T t) /
      (-2 * affineCoords W (T t) false / (2 * affineCoords W (T t) true)))
      (𝓝[≠] (0 : K)) (𝓝 q⁻¹) := by
    have hs := curveBoxSlopeParameter (fun t => affineCoords W (T t) false)
      (fun t => 2 * affineCoords W (T t) true) hx hy hqx (-4*W.a₄) (-4*W.a₆)
      (ht.mono fun t h => curveBoxShortEqn W h₁ h₂ h₃ (T t) h)
    have hw := hry.const_mul (-2 : K)
    rw [mul_zero] at hw
    obtain ⟨ng,lim⟩ := curveBoxRegularLimit hs hw f g hg
    rw [hf,div_self hg] at lim
    have he := lim.const_mul q⁻¹
    rw [mul_one] at he
    apply he.congr'
    filter_upwards [reg,hx,hy,ng] with t eq nx ny nz
    have sn := div_ne_zero (mul_ne_zero (by norm_num : (-2 : K) ≠ 0) nx) ny
    dsimp only at eq ⊢
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul,← mul_div_assoc,div_eq_div_iff nz sn,mul_comm]
    exact eq.symm
  obtain ⟨a,ha,ideal⟩ := curveBoxSectionScalar U U e
  obtain ⟨d,_,he⟩ := curveBoxTangentRatio W U hu neg a ideal
  have atPoint := curveBoxAtNeg.tangent h₁ h₂ h₃ U P hu neg sep a d _ he
    ((law.read h₁ h₃ P hp pu pq).eval U U e a ha P _)
  have lim : Tendsto (fun t => (-2 * affineCoords W (T t) false / (2 * affineCoords W (T t) true)) *
      (curveBoxTangent W U + curveBoxSlope W (U+U) (T t))) (𝓝[≠] (0 : K)) (𝓝 (-1)) := by
    have h := curveBoxSlopeLimitAdd (fun t => affineCoords W (T t) false)
      (fun t => 2 * affineCoords W (T t) true) hx hy hqx hry (-4*W.a₄) (-4*W.a₆)
      (ht.mono fun t h => curveBoxShortEqn W h₁ h₂ h₃ (T t) h)
      (affineCoords W (U+U) false) (2 * affineCoords W (U+U) true) (curveBoxTangent W U)
    simpa only [← mul_sub,mul_div_mul_left _ _ (show (2 : K) ≠ 0 by norm_num),curveBoxSlope] using h
  have hd : -d = -q⁻¹ := by
    refine curveBoxRigidConstant _ _ _ q _ hq ?_ hc lim ?_
    · filter_upwards [hx,hy] with t x y
      exact div_ne_zero (mul_ne_zero (by norm_num) x) y
    filter_upwards [ht,curveBoxSlopeAvoid W T hx hqx (U+U),curveBoxSlopeAvoid W T hx hqx U]
      with t nt st su
    exact curveBoxAtNeg.tangent h₁ h₂ h₃ U _ hu neg st a d _ he
      ((law.read h₁ h₃ _ nt su su).eval U U e a ha _ _)
  have coc := curveBoxTangentSlope W h₁ h₂ h₃ U P hu hp neg pu.symm sep
    (by rw [add_comm U P]; exact sum)
  rw [curveBoxSlope_comm W P (U+U),curveBoxSlope_comm W U P,add_comm U P] at coc
  rw [coc,hd] at atPoint
  rw [mul_left_comm,atPoint,neg_mul_neg,mul_inv_cancel₀ hq]

end Q484.JointCrystal
