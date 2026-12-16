import Q484.JointCrystal.CurveBoxSigmaZeta
import Q484.JointCrystal.CurveBoxSigmaChordClear
import Q484.JointCrystal.CurveBoxSigmaNorm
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

private theorem zetaSub {q a b : K} {M N : PowerSeries K}
    (hm : SeriesValue q M a) (hn : SeriesValue q N b) : SeriesValue q (M-N) (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hm.add ((SeriesValue.const q (-1)).mul hn)

private theorem zetaScalar (t m x y dx dy c : K) (nt : t ≠ 0) (nx : x ≠ 0) (ny : y ≠ 0)
    (eq : t*m*(x*y) = t*(dx*y-dy*x-c*x*y)) :
    dx/x - dy/y - c = m := by
  have e := mul_left_cancel₀ nt (show t*(m*(x*y)) = t*(dx*y-dy*x-c*x*y) by
    rw [← mul_assoc t m]; exact eq)
  field_simp
  linear_combination -e

include alg ell h₁ h₃ ht hX hY in
theorem sigmaZetaValue (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hv : D.X₀ = 1 + X^2*v) (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R) :
    ∀ᶠ q : K in 𝓝[≠] 0, ∀ (z : K)
    (hz : R*‖z‖ < 1) (hn : hValue (X*B) z ≠ 0)
    (hp : d.germPoint z ≠ 0)
    (curve : ∀ᶠ u in 𝓝[≠] (0 : K), affineCoords W (d.germPoint (z+u)) false =
      curveBoxSlope W (d.germPoint z) (d.germPoint u)^2 -
      affineCoords W (d.germPoint z) false - affineCoords W (d.germPoint u) false)
    (curv : ∀ᶠ u in 𝓝[≠] (0 : K), hValue (sigmaCurv (X*B)) (z+u) =
      -(affineCoords W (d.germPoint (z+u)) false + a) * (hValue (X*B) (z+u))^2)
    (_hne : affineCoords W (d.germPoint z) false ≠ affineCoords W (d.germPoint q) false)
    (_hnz : hValue (X*B) (z+q) ≠ 0),
    hValue (derivative (X*B)) (z+q) / hValue (X*B) (z+q) -
      hValue (derivative (X*B)) q / hValue (X*B) q -
      hValue (derivative (X*B)) z / hValue (X*B) z =
      curveBoxSlope W (d.germPoint z) (d.germPoint q) := by
  have small (r : ℝ) : ∀ᶠ q : K in 𝓝[≠] 0, r * ‖q‖ < 1 :=
    ((continuousAt_const.mul continuousAt_id.norm).eventually
      (gt_mem_nhds (by simp : r * ‖(0 : K)‖ < 1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [D.sigmaChordClear p d h₁ h₃ ht hX hY,
    D.shortGermCoords p d h₁ h₃ ht hX hY, small D.B, small R,
    (curveBoxSigmaNorm hb hσ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q clear coords hq hq' normq nq
  intro z hz hn hp curve curv ne nz
  obtain ⟨_,na,nb,_,_,es⟩ := coords
  have nt : hValue d.t q ≠ 0 := by
    rw [← es]
    exact div_ne_zero (mul_ne_zero (by norm_num) na) nb
  have ns : hValue (X*B) q ≠ 0 := norm_ne_zero_iff.mp
    (normq.trans_ne (norm_ne_zero_iff.mpr (show q ≠ 0 from nq)))
  have both {P : PowerSeries K} {A : ℝ} (h : ∀ n, ‖coeff n P‖ ≤ A*R^n) :
      SeriesValue q P (hValue P q) ∧
      SeriesValue q (curveBoxTaylorSeries P z) (hValue P (z+q)) := by
    have hs := hValue_summable h hR hq'
    have hu := hValue_summable (curveBoxTaylorSeries_bound h hR hz) hR hq'
    rw [← curveBoxTaylorValue h hR hz hq']
    exact ⟨⟨hs.of_norm.hasSum,hs⟩,⟨hu.of_norm.hasSum,hu⟩⟩
  obtain ⟨sq,sz⟩ := both hσ
  obtain ⟨dq,dz⟩ := both (curveBoxTaylorDerivativeBound hσ)
  rw [← curveBoxTaylorSeries_derivative] at dz
  have hbnd := (hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY).1
  rw [ht] at hbnd
  have st : SeriesValue q d.t (hValue d.t q) := by
    have h := hValue_summable (P := d.t) (A := 1) (fun n => by simpa using hbnd n)
      (zero_le_one.trans D.hB) hq
    exact ⟨h.of_norm.hasSum,h⟩
  have eq := D.sigmaZeta p d h₁ h₃ ht hX hY B a z h₂ hg₂ hg₃ hv hb hdb hc hσ hR
    hz hn hp curve curv
  dsimp only at eq
  rw [ht,mul_assoc (D.shiftA _ _)] at eq
  apply zetaScalar _ _ _ _ _ _ _ nt nz ns
  exact clear _ ne _ _ _ _ eq.symm (sz.mul sq)
    (st.mul (zetaSub (zetaSub (dz.mul sq) (dq.mul sz))
      (((SeriesValue.const q _).mul sz).mul sq)))

end Q484.JointCrystal.CurveBoxShort

