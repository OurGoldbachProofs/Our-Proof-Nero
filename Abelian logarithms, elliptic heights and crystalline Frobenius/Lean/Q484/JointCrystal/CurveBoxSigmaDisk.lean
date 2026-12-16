import Q484.JointCrystal.CurveBoxSigmaReadout
import Q484.JointCrystal.CurveBoxSigmaSum
import Q484.JointCrystal.CurveBoxSigmaNeighborhood
import Q484.JointCrystal.CurveBoxSigmaNorm
import Q484.JointCrystal.CurveBoxSigmaFormalValue
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxSigmaChord
import Q484.JointCrystal.CurveBoxSigmaTaylor

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem sigmaDisk [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R) :
    ∃ S ∈ 𝓝[≠] (0 : K), (∀ z ∈ S, ‖hValue (X*B) z‖ = ‖z‖) ∧
      ∀ z ∈ S, ∀ q ∈ S, ∀ t g : K, ‖-t*q‖ₑ < (NormedSpace.expSeries K K).radius →
      SeriesValue q (D.shiftH (affineCoords W (d.germPoint z) false)
        (2*affineCoords W (d.germPoint z) true)
        (t - hValue (derivative (X*B)) z / hValue (X*B) z)) g →
      g = hValue d.t q * hValue (X*B) (z+q) / (hValue (X*B) z * hValue (X*B) q) *
        NormedSpace.exp (-(t*q)) := by
  have small : ∀ᶠ z : K in 𝓝 0, R*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  have h := (small.filter_mono nhdsWithin_le_nhds).and
    ((curveBoxMarkedGerm p d h₁ h₃).and ((D.sigmaOrigin p d h₁ h₃ ht hX hY).and
      ((curveBoxSigmaSum p W h₁ h₂ h₃ d).and
        ((D.sigmaNeighborhood p d h₁ h₃ hX B a hc hσ hR).and
          (((curveBoxSigmaNorm hb hσ).filter_mono nhdsWithin_le_nhds).and
            (show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin))))))
  refine ⟨_,h,fun _ hz => hz.2.2.2.2.2.1,?_⟩
  intro z hz q hq t g hexp hH
  obtain ⟨sz,hp,_,curve,curv,nz,z₀⟩ := hz
  obtain ⟨sq,_,hs,_,_,nq,q₀⟩ := hq
  exact D.sigmaReadout p d h₁ h₃ ht hX hY B a z q t g h₂ hg₂ hg₃ (D.sigmaCoordinate d hX) hb hdb hc hσ hR sz sq
    (norm_ne_zero_iff.mp (nz.trans_ne (norm_ne_zero_iff.mpr z₀)))
    (norm_ne_zero_iff.mp (nq.trans_ne (norm_ne_zero_iff.mpr q₀)))
    hp.1 (curve.mono fun _ e => e.2.2) curv hexp hs.1 hH

end Q484.JointCrystal.CurveBoxShort


