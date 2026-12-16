import Q484.Smooth.GridSlice
import Q484.Smooth.Normalize
import Q484.Smooth.TailBudget

namespace Q484.Smooth

/-- Both corrected tests on the full grid lie in the closed unit disk. -/
theorem gridValue_bound (N s m H : ℕ) {x : ℝ} (hx : 1024 ≤ x)
    (t : Fin (m*s) × Bool) (p : testGrid H m N) :
    ‖gridValue N s m H x t p‖ ≤ 1 := by
  have hp : 0 < x := by linarith
  let a := (finProdFinEquiv (m := m) (n := s)).symm t.1
  let θ := (2 : ℝ)^a.2.val * ((p.2 a.1).val / (N : ℝ))
  let v := fun b => correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊) (1/x) b θ
  have hc := corrected_cosine_bounds (cosine_tail_budget hx).1
    (by positivity : 0 ≤ 1 / x) θ
  have hs : v false + v true = 1 := hc.1
  have hn (b : Bool) : 0 ≤ v b := (hc.2 b).1
  change ‖(v t.2 : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn _)]
  cases t.2 <;> linarith only [hs, hn false, hn true]

end Q484.Smooth
