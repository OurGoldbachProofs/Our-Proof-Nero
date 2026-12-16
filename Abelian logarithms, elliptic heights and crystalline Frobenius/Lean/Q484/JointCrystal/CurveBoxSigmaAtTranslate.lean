import Q484.JointCrystal.CurveBoxSigmaOrigin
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
theorem sigmaAtTranslate (σ : PowerSeries K) (a z : K) {A B : ℝ}
    (hσ : ∀ n, ‖coeff n σ‖ ≤ A*B^n) (hB : 0 ≤ B) (hz : B*‖z‖ < 1)
    (hn : hValue σ z ≠ 0)
    (curve : ∀ᶠ q in 𝓝[≠] (0 : K), affineCoords W (d.germPoint (z+q)) false =
      curveBoxSlope W (d.germPoint z) (d.germPoint q)^2 -
      affineCoords W (d.germPoint z) false - affineCoords W (d.germPoint q) false)
    (curv : ∀ᶠ q in 𝓝[≠] (0 : K), hValue (sigmaCurv σ) (z+q) =
      -(affineCoords W (d.germPoint (z+q)) false + a) * (hValue σ (z+q))^2) :
    ∃ r : PowerSeries K, sigmaCurv (curveBoxTaylorSeries σ z) =
        -(r+C a)*(curveBoxTaylorSeries σ z)^2 ∧
      (hParameter D.X₀ D.Y₀)^2*r*X^2 =
        (D.shiftA (affineCoords W (d.germPoint z) false) (2*affineCoords W (d.germPoint z) true))^2*X^2 -
        (hParameter D.X₀ D.Y₀)^2*(C (affineCoords W (d.germPoint z) false)*X^2+D.X₀) := by
  apply curveBoxSigmaChord
  · simp [hParameter]
  · rwa [curveBoxTaylorSeries_zero]
  have small : ∀ᶠ q : K in 𝓝 0, B*‖q‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [curve,curv,small.filter_mono nhdsWithin_le_nhds,
    D.sigmaOrigin p d h₁ h₃ ht hX hY,
    D.sigmaChordEval p d h₁ h₃ ht hX hY (d.germPoint z)] with q hc he hq h hA
  refine ⟨_,_,_,hValue σ (z+q),a,h.1,hA,h.2,?_,SeriesValue.const q a,?_⟩
  · have s := hValue_summable (curveBoxTaylorSeries_bound hσ hB hz) hB hq
    rw [← curveBoxTaylorValue hσ hB hz hq]
    exact ⟨s.of_norm.hasSum,s⟩
  · rw [hc] at he
    rw [← he]
    exact curveBoxSigmaTaylor hσ hB hz hq

end Q484.JointCrystal.CurveBoxShort
