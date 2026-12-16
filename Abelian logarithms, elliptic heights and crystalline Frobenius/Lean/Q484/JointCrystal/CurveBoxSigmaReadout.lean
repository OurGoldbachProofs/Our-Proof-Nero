import Q484.JointCrystal.CurveBoxSigmaAtTranslate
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
theorem sigmaReadout (B : PowerSeries K) (a z q t g : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hv : D.X₀ = 1 + X^2*v) (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    (hz : R*‖z‖ < 1) (hq : R*‖q‖ < 1) (hn : hValue (X*B) z ≠ 0)
    (hnq : hValue (X*B) q ≠ 0) (hp : d.germPoint z ≠ 0)
    (curve : ∀ᶠ u in 𝓝[≠] (0 : K), affineCoords W (d.germPoint (z+u)) false =
      curveBoxSlope W (d.germPoint z) (d.germPoint u)^2 -
      affineCoords W (d.germPoint z) false - affineCoords W (d.germPoint u) false)
    (curv : ∀ᶠ u in 𝓝[≠] (0 : K), hValue (sigmaCurv (X*B)) (z+u) =
      -(affineCoords W (d.germPoint (z+u)) false + a) * (hValue (X*B) (z+u))^2)
    (hexp : ‖-t*q‖ₑ < (NormedSpace.expSeries K K).radius)
    (hs : SeriesValue q (hParameter D.X₀ D.Y₀) (hValue d.t q))
    (hH : SeriesValue q (D.shiftH (affineCoords W (d.germPoint z) false)
      (2*affineCoords W (d.germPoint z) true)
      (t - hValue (derivative (X*B)) z / hValue (X*B) z)) g) :
    g = hValue d.t q * hValue (X*B) (z+q) / (hValue (X*B) z * hValue (X*B) q) *
      NormedSpace.exp (-(t*q)) := by
  obtain ⟨r,hd,ch⟩ := D.sigmaAtTranslate p d h₁ h₃ ht hX hY (X*B) a z hσ hR hz hn curve curv
  have he := curveBoxShortEqn W h₁ h₂ h₃ _ hp
  rw [← hg₂,← hg₃] at he
  have hZ : SeriesValue q (curveBoxTaylorSeries (X*B) z) (hValue (X*B) (z+q)) := by
    have h := hValue_summable (curveBoxTaylorSeries_bound hσ hR hz) hR hq
    rw [← curveBoxTaylorValue hσ hR hz hq]
    exact ⟨h.of_norm.hasSum,h⟩
  have h := hValue_summable hσ hR hq
  have e := D.shiftSigmaFormalValue _ _ t B _ v r (C a) he hv hb hdb
    (by rwa [curveBoxTaylorSeries_zero]) hc hd ch hexp (g := g)
    (by rwa [curveBoxTaylorSeries_derivative,curveBoxTaylorSeries_zero,curveBoxTaylorSeries_zero])
    hs (b := hValue (X*B) q) ⟨h.of_norm.hasSum,h⟩ hZ
  rw [curveBoxTaylorSeries_zero,neg_mul,mul_assoc g] at e
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero hn hnq)]
  exact e

end Q484.JointCrystal.CurveBoxShort
