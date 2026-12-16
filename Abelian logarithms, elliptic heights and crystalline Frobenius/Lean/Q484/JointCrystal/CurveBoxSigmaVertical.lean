import Q484.JointCrystal.CurveBoxSigmaTaylor
import Q484.Signed.SigmaPointValue

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid Q484.Signed Filter Topology
variable {K : Type*} [NormedField K] [CompleteSpace K] {B : PowerSeries K} {A R : ℝ}

theorem curveBoxSigmaLimit (hP : ∀ n, ‖coeff n B‖ ≤ A*R^n) (hR : 0 ≤ R) :
    Tendsto (hValue B) (𝓝[≠] (0 : K)) (𝓝 (constantCoeff B)) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hP 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small : ∀ᶠ z : K in 𝓝 0, R*‖z‖ < 1/2 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  have small' : ∀ᶠ z : K in 𝓝 0, (2*A*R)*‖z‖ < ε :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,
    small'.filter_mono nhdsWithin_le_nhds] with z hz hεz
  have hs := hValue_summable hP hR (show R*‖z‖ < 1 by linarith)
  have ht : Summable (fun n : ℕ => ‖B.coeff (n+1) * z^(n+1)‖) :=
    (summable_nat_add_iff 1).mpr hs
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (A*(R*‖z‖))
  rw [dist_eq_norm,hValue,hs.of_norm.tsum_eq_zero_add,coeff_zero_eq_constantCoeff,
    pow_zero,mul_one,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ht).trans_lt ((ht.tsum_le_tsum ?_ hg).trans_lt ?_)
  · intro n
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right (hP _) (by positivity : 0 ≤ ‖z‖^(n+1))).trans ?_
    rw [mul_assoc,← mul_pow,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz.le _) (by positivity)
  · rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)]
    norm_num
    linarith

theorem curveBoxSigmaVertical [IsUltrametricDist K]
    (h0 : constantCoeff B = 1) (hd : constantCoeff (derivative B) = 0)
    (hP : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) (hR : 0 ≤ R) :
    ∀ᶠ z : K in 𝓝[≠] 0, ‖hValue (derivative (X*B)) z / hValue (X*B) z - z⁻¹‖ ≤ 1 := by
  have hb (n : ℕ) : ‖coeff n B‖ ≤ A*R*R^n := by
    simpa only [coeff_succ_X_mul,pow_succ',mul_assoc] using hP (n+1)
  have ht := curveBoxSigmaLimit hb hR
  have hu := curveBoxSigmaLimit (curveBoxTaylorDerivativeBound hb) hR
  rw [h0] at ht
  rw [hd] at hu
  have hv := (hu.div ht one_ne_zero).norm
  rw [zero_div,norm_zero] at hv
  have small : ∀ᶠ z : K in 𝓝 0, R*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,ht.eventually_ne one_ne_zero,
    hv.eventually (gt_mem_nhds zero_lt_one),
    show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z hz hn hl nz
  have sx : SeriesValue z X z := by simpa using SeriesValue.X_pow z 1
  have sb := hValue_summable hb hR hz
  have sd := hValue_summable (curveBoxTaylorDerivativeBound hb) hR hz
  have b : SeriesValue z B (hValue B z) := ⟨sb.of_norm.hasSum,sb⟩
  have d : SeriesValue z (derivative B) (hValue (derivative B) z) := ⟨sd.of_norm.hasSum,sd⟩
  have e : hValue (derivative (X*B)) z = z*hValue (derivative B) z + hValue B z := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X,mul_one]
    exact ((sx.mul d).add b).1.tsum_eq
  rw [e,show hValue (X*B) z = z*hValue B z from (sx.mul b).1.tsum_eq,
    show (z*hValue (derivative B) z + hValue B z)/(z*hValue B z) - z⁻¹ =
      hValue (derivative B) z / hValue B z by field_simp <;> ring]
  exact le_of_lt hl

end Q484.JointCrystal


