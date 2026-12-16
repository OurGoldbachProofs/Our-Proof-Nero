import Q484.JointCrystal.CurveBoxAtNeg
import Q484.JointCrystal.CurveBoxSlopeAvoid
import Q484.JointCrystal.CurveBoxRigidFactor
import Q484.JointCrystal.CurveBoxRatioCoords

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal Q484.Signed
open scoped nonZeroDivisors
open FractionalIdeal
set_option maxHeartbeats 3000000

theorem curveBoxRigidChart {K α : Type*} [NormedField K] [CharZero K] [DecidableEq K]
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
    (f : W.FunctionField)
    (ideal : spanSingleton W.CoordinateRing⁰ f *
      (sigmaPointIdeal U : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
      sigmaPointIdeal Q = sigmaPointIdeal (U+Q))
    (ev : curveBoxAtNeg (W := W) f P (c P))
    (evt : ∀ᶠ t in l, curveBoxAtNeg (W := W) f (T t) (c (T t))) :
    c P = (-q * (curveBoxSlope W P U + curveBoxSlope W (P+U) Q))⁻¹ := by
  have q0 : Q ≠ 0 := fun e => hQ (by rw [e,smul_zero])
  have uq : U ≠ Q := fun e => hQ (e ▸ hU)
  have uq' : U ≠ -Q := by
    intro e
    rw [e,smul_neg,neg_eq_zero] at hU
    exact hQ hU
  have out : N • (U+Q) ≠ 0 := by rwa [smul_add,hU,zero_add]
  have nz : U+Q ≠ 0 := fun e => out (by rw [e,smul_zero])
  have sep := trace_slope_coordinate W P (U+Q) hp nz
    (fun e => out (e.symm ▸ hP)) (by intro e; apply out; rw [e,smul_neg,hP,neg_zero])
  obtain ⟨d,_,he⟩ := curveBoxRatioCoords U Q hu q0 uq uq' f ideal
  apply curveBoxRigidFactor W h₁ h₂ h₃ T ht hx hy hqx hry N P U Q hP hU hQ hp hu ne neg c q hq hc
  filter_upwards [ht,curveBoxSlopeAvoid W T hx hqx (U+Q),evt] with t nt st et
  exact (curveBoxAtNeg.ratio h₁ h₂ h₃ U Q _ hu q0 uq uq' nt st f d _ he et).trans
    (curveBoxAtNeg.ratio h₁ h₂ h₃ U Q P hu q0 uq uq' hp sep f d _ he ev).symm

end Q484.JointCrystal

