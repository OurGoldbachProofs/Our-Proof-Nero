import Q484.JointCrystal.CurveBoxGermDerivative
import Q484.JointCrystal.CurveBoxSigmaVerticalChart

namespace Q484.JointCrystal.CurveBoxShort
open Q484.HeightGrid Q484.Signed Q484.Crystal PowerSeries Filter Topology
set_option maxHeartbeats 2400000

variable {K V : Type} [NontriviallyNormedField K] [CompleteSpace K]

private theorem germTailValue {F : PowerSeries K} {A B : ℝ}
    (h : ∀ n, ‖coeff n F‖ ≤ A*B^n) (hb : 0 ≤ B) {z : K} (hz : B*‖z‖ < 1) :
    hValue F z = constantCoeff F + z*hValue (hTail F) z := by
  have su := hValue_summable h hb hz
  unfold hValue
  rw [su.of_norm.tsum_eq_zero_add,coeff_zero_eq_constantCoeff,pow_zero,mul_one,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [hTail,coeff_mk,pow_succ']
  ring

theorem germSecondLimit {F : PowerSeries K} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, ‖coeff n F‖ ≤ B^n) (h₁ : coeff 1 F = 0) :
    Tendsto (fun z => (hValue F z - constantCoeff F) / z^2) (𝓝[≠] 0) (𝓝 (coeff 2 F)) := by
  have hh (n : ℕ) : ‖coeff n F‖ ≤ 1*B^n := by simpa using h n
  have ht (n : ℕ) : ‖coeff n (hTail F)‖ ≤ B*B^n := by
    rw [hTail,coeff_mk,← pow_succ']
    exact h _
  have hu (n : ℕ) : ‖coeff n (hTail (hTail F))‖ ≤ B^2*B^n := by
    rw [hTail,coeff_mk,hTail,coeff_mk,← pow_add,add_comm 2 n]
    exact h _
  have lim := curveBoxSigmaLimit hu hb
  have ec : constantCoeff (hTail (hTail F)) = coeff 2 F := by
    rw [← coeff_zero_eq_constantCoeff,hTail,coeff_mk,hTail,coeff_mk]
  rw [ec] at lim
  refine lim.congr' ?_
  have small : ∀ᶠ z : K in 𝓝 0, B*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  have e : constantCoeff (hTail F) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,hTail,coeff_mk]
    exact h₁
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z hz nz
  rw [germTailValue hh hb hz,germTailValue ht hb hz,e]
  field_simp
  <;> ring

variable [CharZero K] [IsUltrametricDist K] [DecidableEq K] [AddCommGroup V]

theorem germVerticalLimit (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] {W : WeierstrassCurve K} [W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3) :
    Tendsto (fun z => (affineCoords W.toAffine (d.germPoint z) true /
      affineCoords W.toAffine (d.germPoint z) false + z⁻¹)/z) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨a,b,c,e⟩ := D.germDerivative
  have hb := zero_le_one.trans D.hB
  have hx := germSecondLimit hb D.hX a
  have hy := germSecondLimit hb D.hY c
  have tx := curveBoxSigmaLimit (A := 1) (B := D.X₀) (fun n => by simpa using D.hX n) hb
  rw [D.hx,b] at hx
  rw [D.hy,e] at hy
  rw [D.hx] at tx
  have lim := (hx.sub hy).div tx one_ne_zero
  rw [sub_zero,zero_div] at lim
  refine lim.congr' ?_
  have small : ∀ᶠ z : K in 𝓝 0, D.B*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,tx.eventually_ne one_ne_zero,
    D.shortGermCoords p d h₁ h₃ ht hX hY,
    show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z hz nx he nz
  obtain ⟨_,na,_,_,_,et⟩ := he
  have sum (P : PowerSeries K) (hp : ∀ n, ‖P.coeff n‖ ≤ D.B^n) :
      Summable (fun n : ℕ => ‖P.coeff n * z^n‖) :=
    hValue_summable (A := 1) (fun n => by simpa using hp n) hb hz
  have sx : SeriesValue z X z := by simpa using SeriesValue.X_pow z 1
  have ux : SeriesValue z D.X₀ (hValue D.X₀ z) := ⟨(sum _ D.hX).of_norm.hasSum,sum _ D.hX⟩
  have hs := (hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY).1
  have eq := (hParameter_identities D.hx D.hy).1
  rw [ht] at hs eq
  have ht0 := (D.shortEvaluate d ht hX hY hz).2.2 nz
  have ee := hValue_mul (sum _ hs) (sum _ D.hY)
  rw [eq,show hValue (X*D.X₀) z = z*hValue D.X₀ z from (sx.mul ux).1.tsum_eq] at ee
  have ey : hValue D.Y₀ z = z*hValue D.X₀ z / hValue d.t z :=
    (eq_div_iff ht0).mpr (by rw [mul_comm,← ee])
  have er (x y : K) (hx : x ≠ 0) : -(2*y/(-2*x)) = y/x := by field_simp <;> ring
  have et' := congrArg (fun u : K => -u⁻¹) et
  rw [inv_div,er _ _ na] at et'
  simp only [Pi.div_apply]
  rw [et',ey]
  field_simp
  <;> ring

end Q484.JointCrystal.CurveBoxShort



