import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace Q484.FourierCut

open Filter Topology

theorem iteratedDeriv_real_axis {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (a : ℕ) :
    iteratedDeriv a (fun t : ℝ => f t) x = iteratedDeriv a f (x : ℂ) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have he : iteratedDeriv a (fun t : ℝ => f t) =ᶠ[𝓝 x]
        (fun t : ℝ => iteratedDeriv a f (t : ℂ)) := by
      filter_upwards [(Complex.continuous_ofReal.continuousAt (x := x)).eventually
        hf.eventually_analyticAt] with t ht
      exact ih ht
    rw [he.deriv_eq]
    have hd : AnalyticAt ℂ (iteratedDeriv a f) (x : ℂ) := by
      clear he ih
      induction a with
      | zero => simpa using hf
      | succ k hk => rw [iteratedDeriv_succ]; exact hk.deriv
    exact hd.differentiableAt.hasDerivAt.comp_ofReal.deriv

theorem cauchy_real_axis {f : ℂ → ℂ} {x η B : ℝ} {a q : ℕ}
    (hη : 0 < η) (hB : 0 ≤ B) (ha : a ≤ q)
    (hf : DiffContOnCl ℂ f (Metric.ball (x : ℂ) η))
    (hb : ∀ z ∈ Metric.sphere (x : ℂ) η, ‖f z‖ ≤ B) :
    ‖iteratedDeriv a (fun t : ℝ => f t) x‖ ≤ B * ((q : ℝ) / η) ^ a := by
  have han : AnalyticAt ℂ f (x : ℂ) :=
    hf.differentiableOn.analyticAt (Metric.ball_mem_nhds _ hη)
  rw [iteratedDeriv_real_axis han]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hη hf hb).trans ?_
  have hfac : (a.factorial : ℝ) ≤ (q : ℝ) ^ a := by
    exact_mod_cast (Nat.factorial_le_pow a).trans (Nat.pow_le_pow_left ha a)
  rw [div_pow, ← mul_div_assoc, mul_comm B]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hB) (by positivity)

end Q484.FourierCut
