import Q484.JointCrystal.CurveBoxSigmaZetaValue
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
theorem sigmaZetaDisk [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R) :
    ∃ r : ℝ, 0 < r ∧ ∀ z q : K, ‖z‖ < r → ‖q‖ < r → z ≠ 0 → q ≠ 0 →
      affineCoords W (d.germPoint z) false ≠ affineCoords W (d.germPoint q) false →
      z+q ≠ 0 →
      hValue (derivative (X*B)) (z+q) / hValue (X*B) (z+q) =
        hValue (derivative (X*B)) z / hValue (X*B) z +
        hValue (derivative (X*B)) q / hValue (X*B) q +
        curveBoxSlope W (d.germPoint z) (d.germPoint q) := by
  have small : ∀ᶠ z : K in 𝓝 0, R*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  have ev := D.sigmaZetaValue p d h₁ h₃ ht hX hY B a h₂ hg₂ hg₃
    (D.sigmaCoordinate d hX) hb hdb hc hσ hR
  have h := (small.filter_mono nhdsWithin_le_nhds).and
    ((curveBoxMarkedGerm p d h₁ h₃).and ((curveBoxSigmaSum p W h₁ h₂ h₃ d).and
      ((D.sigmaNeighborhood p d h₁ h₃ hX B a hc hσ hR).and
        (((curveBoxSigmaNorm hb hσ).filter_mono nhdsWithin_le_nhds).and ev))))
  obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨r,hr,?_⟩
  intro z q hz hq nz nq ne ns
  have sz : z ∈ Metric.ball (0 : K) r := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have sq : q ∈ Metric.ball (0 : K) r := by simpa only [Metric.mem_ball,dist_zero_right] using hq
  have ss : z+q ∈ Metric.ball (0 : K) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hz hq)
  obtain ⟨rz,hp,curve,curv,vz,_⟩ := good sz nz
  obtain ⟨_,_,_,_,_,applyq⟩ := good sq nq
  obtain ⟨_,_,_,_,vs,_⟩ := good ss ns
  have eq := applyq z rz (norm_ne_zero_iff.mp (vz.trans_ne (norm_ne_zero_iff.mpr nz)))
    hp.1 (curve.mono fun _ e => e.2.2) curv ne
    (norm_ne_zero_iff.mp (vs.trans_ne (norm_ne_zero_iff.mpr ns)))
  rw [← eq]
  abel

end Q484.JointCrystal.CurveBoxShort
