import Q484.Stopping.SelectedSide
import Q484.Upper.SelectedNodeBudgetLe

namespace Q484.Upper
open Q484.Stopping
open Q484.Main Q484.Criterion Q484.Scales Q484.Readout Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 2400000

theorem nodeSelectedSide {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p b d : ℕ} {j q : ℕ → ℕ}
    (hd : 0 < d) (hk : 0 < k) (hb : 100*d*k ≤ b)
    (hs : ∀ᶠ n in atTop, SelectedAt k τ U v p b d n (j n) (q n)) :
    ∀ᶠ n in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) n (j n)
      let P := primeWindowSet (window b n (j n))
      let m := sampledIndex F P (q n)
      let D := degree b n (j n)
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter ι) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Letter ι) ℤ),
        w ≤ d → B * A = 1 →
        (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b n (j n)) →
        ∀ e : Fin d ≃ (Fin k → Letter ι), let x := fun i y => A (e y) i
          (∀ i, ‖x i‖ ≤ (2:ℝ)^(m^2)) ∧
          (∀ i, sideMultiplier (fun t => ‖x t‖) D (2*(1/(b:ℝ))*k) (1/2) i ≤ m) ∧
          ∀ t : ℕ, D ≤ t →
          (D:ℝ)^((1:ℝ)/2 + 2*(1/(b:ℝ))*k*w) * (∏ i, ‖x i‖) ≤ t := by
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨scale,small⟩ := selected_scales hb' hs
  filter_upwards [selected_side hb' hs (1/(b:ℝ)), scale.D_top.eventually (eventually_ge_atTop 1),
    small.bound (by positivity : (0:ℝ) < 1/(4*(d:ℝ)))] with n side hD hlog
  intro F P m D w A B hw' hBA hA e x
  obtain ⟨hentry,hsides⟩ := side A hA
  have hv (i : Fin w) : ‖x i‖ ≤ (2:ℝ)^(m^2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro y
    have hi := hentry (e y) i
    rw [Complex.norm_intCast] at hi
    rw [Int.norm_eq_abs]
    exact hi
  refine ⟨hv, (hsides e).1, ?_⟩
  have hx : ∀ i, x i ≠ 0 := by
    intro i hi
    have hz (y : Fin k → Letter ι) : A y i = 0 := by
      obtain ⟨z,rfl⟩ := e.surjective y
      exact congrFun hi z
    have hg := congrArg (fun M : Matrix (Fin w) (Fin w) ℤ => M i i) hBA
    simp [Matrix.mul_apply, hz] at hg
  intro t ht
  have hmax (i : Fin w) : ‖x i‖ ≤ (2:ℝ)^Scales.count b n (j n) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro y
    rw [Int.norm_eq_abs]
    exact_mod_cast hA i (e y)
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
  have hbcast : (100:ℝ)*d*k ≤ b := by exact_mod_cast hb
  have hle := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 100*d*k) hbcast
  refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD'
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (Nat.cast_nonneg k))
      (Nat.cast_nonneg w)) (1/2:ℝ))) (by positivity)) ?_
  apply test_product_budget hd hk hw' x hx (B := (2:ℝ)^Scales.count b n (j n)) (by positivity) hmax hD' (by exact_mod_cast ht)
  change ‖Real.log ((2:ℝ)^Scales.count b n (j n))‖ ≤ 1/(4*(d:ℝ))*‖Real.log (D:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hD')] at hlog
  exact (le_abs_self _).trans hlog

end Q484.Upper
