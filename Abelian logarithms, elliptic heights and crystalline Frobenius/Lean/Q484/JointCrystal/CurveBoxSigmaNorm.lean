import Q484.Signed.SigmaRadius
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid Q484.Signed Filter Topology IsUltrametricDist

theorem curveBoxSigmaNorm {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {B : PowerSeries K} {A R : ℝ} (h₀ : constantCoeff B = 1)
    (h : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) :
    ∀ᶠ z in 𝓝 (0 : K), ‖hValue (X*B) z‖ = ‖z‖ := by
  have h' (n : ℕ) : ‖coeff n (X*B)‖ ≤ (|A|+1) * (|R|+1)^n := by
    refine (h n).trans ((le_abs_self _).trans ?_)
    rw [abs_mul,abs_pow]
    gcongr <;> linarith
  have hzero : coeff 0 (X*B) = 0 := by simp [coeff_zero_eq_constantCoeff]
  have hone : coeff 1 (X*B) = 1 := by
    change coeff (0+1) (X*B) = 1
    rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff,h₀]
  obtain ⟨r,hr,small⟩ := sigma_linear_radius (a := fun n => coeff n (X*B))
    (B := |R|+1) (C := |A|+1) (by positivity) (by positivity) h' hzero
    (hone.trans_ne one_ne_zero)
  filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  by_cases hn : z = 0
  · subst z
    have ez : hValue (X*B) 0 = 0 := by
      unfold hValue
      rw [tsum_eq_single 0]
      · rw [hzero,zero_mul]
      · intro n en
        simp [zero_pow en]
    rw [ez]
  obtain ⟨hq,he⟩ := small z hn hz
  have hs : ‖hValue (X*B) z - z‖ < ‖z‖ := by
    simpa only [hone,one_mul,hValue] using
      he _ (sigma_hasSum (a := fun n => coeff n (X*B)) (by positivity) h' hq)
  have eq := norm_add_eq_max_of_norm_ne_norm hs.ne
  rwa [sub_add_cancel,max_eq_right hs.le] at eq

end Q484.JointCrystal

