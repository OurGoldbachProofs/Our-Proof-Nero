import Q484.JointCrystal.CurveBoxSigmaVertical

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid Q484.Signed Filter Topology
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {B v : PowerSeries K} {a : K} {A R : ℝ}

theorem curveBoxGermZetaLimit (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hv : constantCoeff v = 0) (hP : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) (hR : 0 ≤ R) :
    Tendsto (fun z => (hValue (derivative (X*B)) z / hValue (X*B) z - z⁻¹)/z)
      (𝓝[≠] (0 : K)) (𝓝 (-a)) := by
  obtain ⟨J,hJ⟩ := X_dvd_iff.mpr hdb
  have c : constantCoeff (derivative (derivative B)) = -a := by
    simpa [sigmaCurv,hb,hdb,hv] using congrArg constantCoeff hc
  rw [hJ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X] at c
  have cj : constantCoeff J = -a := by simpa using c
  have bnd (n : ℕ) : ‖coeff n B‖ ≤ A*R*R^n := by
    simpa only [coeff_succ_X_mul,pow_succ',mul_assoc] using hP (n+1)
  have jb (n : ℕ) : ‖coeff n J‖ ≤ A*R*R*R*R^n := by
    simpa only [hJ,coeff_succ_X_mul,pow_succ',mul_assoc] using
      curveBoxTaylorDerivativeBound bnd (n+1)
  have lim := curveBoxSigmaLimit bnd hR
  have lj := curveBoxSigmaLimit jb hR
  rw [hb] at lim
  rw [cj] at lj
  have rat := lj.div lim one_ne_zero
  rw [div_one] at rat
  refine rat.congr' ?_
  have small : ∀ᶠ z : K in 𝓝 0, R*‖z‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,lim.eventually_ne one_ne_zero,
    show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z hz hn nz
  have sx : SeriesValue z X z := by simpa using SeriesValue.X_pow z 1
  have sb := hValue_summable bnd hR hz
  have sj := hValue_summable jb hR hz
  have b : SeriesValue z B (hValue B z) := ⟨sb.of_norm.hasSum,sb⟩
  have j : SeriesValue z J (hValue J z) := ⟨sj.of_norm.hasSum,sj⟩
  have e : hValue (derivative (X*B)) z = z*(z*hValue J z) + hValue B z := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X,mul_one,hJ]
    exact ((sx.mul (sx.mul j)).add b).1.tsum_eq
  change hValue J z / hValue B z = (hValue (derivative (X*B)) z / hValue (X*B) z - z⁻¹)/z
  rw [e,show hValue (X*B) z = z*hValue B z from (sx.mul b).1.tsum_eq]
  field_simp <;> ring

end Q484.JointCrystal

