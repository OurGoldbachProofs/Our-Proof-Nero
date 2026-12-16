import Q484.JointCrystal.CurveBoxSigmaVertical
import Q484.JointCrystal.CurveBoxShortGerm
import Q484.HeightGrid.HKernel

namespace Q484.JointCrystal.CurveBoxShort
open Q484.HeightGrid Q484.Signed Q484.Crystal PowerSeries Filter Topology
set_option maxHeartbeats 2400000

variable {K V : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] [IsUltrametricDist K] [DecidableEq K] [AddCommGroup V]

private theorem verticalUnit {U : PowerSeries K} {B : ℝ}
    (hu : constantCoeff U = 1) (du : constantCoeff (derivative U) = 0)
    (hb : 0 ≤ B) (h : ∀ n, ‖coeff n U‖ ≤ B^n) :
    ∀ᶠ z : K in 𝓝[≠] 0, ‖-(hValue (X*U) z)⁻¹ + z⁻¹‖ ≤ 1 := by
  have hh (n : ℕ) : ‖coeff n U‖ ≤ 1*B^n := by simpa using h n
  have ht (n : ℕ) : ‖coeff n (hTail U)‖ ≤ B*B^n := by
    rw [hTail,coeff_mk,← pow_succ']
    exact h _
  have dz : constantCoeff (hTail U) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_derivative] at du
    rw [← coeff_zero_eq_constantCoeff,hTail,coeff_mk]
    simpa using du
  have tu := curveBoxSigmaLimit hh hb
  have tt := curveBoxSigmaLimit ht hb
  rw [hu] at tu
  rw [dz] at tt
  have tv := (tt.div tu one_ne_zero).norm
  rw [zero_div,norm_zero] at tv
  have small : ∀ᶠ z : K in 𝓝 0, B*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,tu.eventually_ne one_ne_zero,
    tv.eventually (gt_mem_nhds zero_lt_one),
    show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z hz hn hl nz
  have sx : SeriesValue z X z := by simpa using SeriesValue.X_pow z 1
  have su := hValue_summable hh hb hz
  have u : SeriesValue z U (hValue U z) := ⟨su.of_norm.hasSum,su⟩
  have e : hValue U z = 1 + z*hValue (hTail U) z := by
    unfold hValue
    rw [su.of_norm.tsum_eq_zero_add,coeff_zero_eq_constantCoeff,hu,pow_zero,mul_one,
      ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [hTail,coeff_mk,pow_succ']
    ring
  rw [show hValue (X*U) z = z*hValue U z from (sx.mul u).1.tsum_eq,
    show -(z*hValue U z)⁻¹ + z⁻¹ = hValue (hTail U) z / hValue U z by
      field_simp
      rw [e]
      ring]
  exact le_of_lt hl

theorem sigmaVerticalChart (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] {W : WeierstrassCurve K} [W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)
    (hv : D.X₀ = 1+X^2*v) :
    ∀ᶠ z : K in 𝓝[≠] 0, ‖affineCoords W.toAffine (d.germPoint z) true /
      affineCoords W.toAffine (d.germPoint z) false + z⁻¹‖ ≤ 1 := by
  have hu : constantCoeff (D.X₀ * D.Y₀⁻¹) = 1 := by simp [D.hx,D.hy]
  have dx : constantCoeff (derivative D.X₀) = 0 := by
    rw [hv]
    simp [pow_two,Derivation.leibniz,smul_eq_mul]
  have dy : constantCoeff (derivative D.Y₀) = 0 := by
    have h := congrArg (fun a : PowerSeries K => constantCoeff (derivative a)) D.ode
    simp [two_mul,Derivation.leibniz,smul_eq_mul,dx] at h
    linear_combination h / 2
  have du : constantCoeff (derivative (D.X₀*D.Y₀⁻¹)) = 0 := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_inv']
    simp [dx,dy]
  have hb := zero_le_one.trans D.hB
  have h := verticalUnit hu du hb (hSeries_mul_bound D.hX (hSeries_inv_bound D.hy D.hY hb) hb)
  filter_upwards [h,D.shortGermCoords p d h₁ h₃ ht hX hY] with z hz he
  obtain ⟨_,nx,_,_,_,et⟩ := he
  rw [← mul_assoc] at hz
  change ‖-(hValue (hParameter D.X₀ D.Y₀) z)⁻¹ + z⁻¹‖ ≤ 1 at hz
  rw [ht,← et,inv_div] at hz
  have e (x y : K) (hx : x ≠ 0) : -(2*y/(-2*x)) = y/x := by field_simp <;> ring
  rwa [e _ _ nx] at hz

end Q484.JointCrystal.CurveBoxShort
