import Q484.JointCrystal.CurveBoxShiftSlope
import Q484.JointCrystal.CurveBoxRegularFrame
import Q484.JointCrystal.CurveBoxRigidChart

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal
set_option maxHeartbeats 3200000

theorem curveBoxShiftRigid {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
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
    (uq : affineCoords W U false ≠ affineCoords W Q false)
    (sep : affineCoords W P false ≠ affineCoords W (U+Q) false)
    (sum : affineCoords W (P+U) false ≠ affineCoords W Q false)
    (c : W.Point → K) (q : K) (hq : q ≠ 0) (frame : CurveBoxRegularFrame U Q q T c) :
    c P * (-q * (curveBoxSlope W P U + curveBoxSlope W (P+U) Q)) = 1 := by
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
  obtain ⟨a,ha,ideal⟩ := curveBoxSectionScalar U Q e
  rw [mul_right_comm] at ideal
  obtain ⟨ne,neg⟩ := curveBoxShiftSeparated W hu hq₀ uq
  obtain ⟨d,_,he⟩ := curveBoxRatioCoords U Q hu hq₀ ne neg a ideal
  have atPoint := curveBoxAtNeg.ratio h₁ h₂ h₃ U Q P hu hq₀ ne neg hp sep a d _ he
    ((law.read h₁ h₃ P hp pu pq).eval U Q e a ha P _)
  have lim := curveBoxSlopePointLimit W h₁ h₂ h₃ T ht hx hy hqx hry U Q
  have hd : -d = -q⁻¹ := by
    refine curveBoxRigidConstant _ _ _ q _ hq ?_ hc lim ?_
    · filter_upwards [hx,hy] with t x y
      exact div_ne_zero (mul_ne_zero (by norm_num) x) y
    filter_upwards [ht,curveBoxSlopeAvoid W T hx hqx (U+Q),curveBoxSlopeAvoid W T hx hqx U,
      curveBoxSlopeAvoid W T hx hqx Q] with t nt st su sq
    exact curveBoxAtNeg.ratio h₁ h₂ h₃ U Q _ hu hq₀ ne neg nt st a d _ he
      ((law.read h₁ h₃ _ nt su sq).eval U Q e a ha _ _)
  have coc := curveBoxShiftSlope W h₁ h₂ h₃ U P Q hu hp hq₀ pu.symm uq sep
    (by rw [add_comm U P]; exact sum)
  rw [curveBoxSlope_comm W P (U+Q),curveBoxSlope_comm W U P,add_comm U P] at coc
  rw [coc,hd] at atPoint
  rw [mul_left_comm,atPoint,neg_mul_neg,mul_inv_cancel₀ hq]

end Q484.JointCrystal
