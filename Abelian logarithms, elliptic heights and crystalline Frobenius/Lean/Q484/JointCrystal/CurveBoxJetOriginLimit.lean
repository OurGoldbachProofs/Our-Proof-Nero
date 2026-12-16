import Q484.JointCrystal.CurveBoxGermTransition
import Q484.JointCrystal.CurveBoxSlopeAvoid
import Q484.JointCrystal.CurveBoxSlopeLimit
import Q484.JointCrystal.CurveBoxRegularLimit

namespace Q484.JointCrystal
open Filter Topology Q484.Crystal MvPolynomial
noncomputable section
set_option maxHeartbeats 2400000

def curveBoxJetOriginNum {K : Type*} [CommRing K] (u v : K) : MvPolynomial Bool K :=
  -C u * X false - C v * X false ^ 2

def curveBoxJetOriginDen {K : Type*} [CommRing K] (a c u : K) : MvPolynomial Bool K :=
  1 - C a * X false * X true - C c * X true ^ 2 - C u * X false ^ 2

theorem curveBoxJetOriginEval {K : Type*} [CommRing K] (a c u v : K) :
    eval 0 (curveBoxJetOriginNum u v) = 0 ∧ eval 0 (curveBoxJetOriginDen a c u) = 1 := by
  simp [curveBoxJetOriginNum,curveBoxJetOriginDen]

theorem curveBoxJetOriginLimit {K α : Type*} [NormedField K] [CharZero K] {l : Filter α}
    (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : α → W.Point) (ht : ∀ᶠ i in l, T i ≠ 0)
    (hx : ∀ᶠ i in l, affineCoords W (T i) false ≠ 0)
    (hy : ∀ᶠ i in l, affineCoords W (T i) true ≠ 0)
    (hqx : Tendsto (fun i => (affineCoords W (T i) false)⁻¹) l (𝓝 0)) (R : W.Point) :
    Tendsto (fun i => curveBoxSlope W R (T i) -
      affineCoords W (T i) true / affineCoords W (T i) false) l (𝓝 0) := by
  have hs := curveBoxSlopeParameter (fun i => affineCoords W (T i) false)
    (fun i => 2 * affineCoords W (T i) true) hx
    (hy.mono fun _ h => mul_ne_zero (by norm_num) h) hqx (-4*W.a₄) (-4*W.a₆)
    (ht.mono fun i h => curveBoxShortEqn W h₁ h₂ h₃ (T i) h)
  have hS : Tendsto (fun i => -affineCoords W (T i) false / affineCoords W (T i) true)
      l (𝓝 0) := by
    apply hs.congr'
    filter_upwards [hy] with i hi
    field_simp
  have hw : Tendsto (fun i => -1 / affineCoords W (T i) true) l (𝓝 0) := by
    have h := hS.mul hqx
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hx,hy] with i hxi hyi
    field_simp
  obtain ⟨fn,gd⟩ := curveBoxJetOriginEval W.a₄ W.a₆ (affineCoords W R false) (affineCoords W R true)
  have lim := (curveBoxRegularLimit hS hw (curveBoxJetOriginNum (affineCoords W R false)
    (affineCoords W R true)) _ (gd.trans_ne one_ne_zero)).2
  rw [fn,zero_div] at lim
  apply lim.congr'
  filter_upwards [ht,hx,hy,curveBoxSlopeAvoid W T hx hqx R] with i hi hxi hyi sep
  have eq : (affineCoords W (T i) true)^2 =
      (affineCoords W (T i) false)^3+W.a₄*affineCoords W (T i) false+W.a₆ := by
    linear_combination (curveBoxShortEqn W h₁ h₂ h₃ (T i) hi) / 4
  simpa [curveBoxOriginPair,curveBoxJetOriginNum,curveBoxJetOriginDen,curveBoxSlope] using
    (curveBoxGermRemainder W.a₄ W.a₆ _ (affineCoords W R true) _ _ _ _ eq hxi hyi
      sep.symm rfl rfl).2.symm

end
end Q484.JointCrystal
