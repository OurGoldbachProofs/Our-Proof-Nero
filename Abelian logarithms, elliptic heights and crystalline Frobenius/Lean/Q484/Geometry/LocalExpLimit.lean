import Q484.Geometry.CurveLog

namespace Q484.Geometry
open Filter Topology

variable {P G L V W : Type*} [AddCommGroup P] [AddCommGroup G]
    [NontriviallyNormedField L] [CharZero L]
    [NormedAddCommGroup V] [NormedSpace L V]
    [NormedAddCommGroup W] [NormedSpace L W]

/-- On a sufficiently small ray the whole scalar ball of radius two
lies in the addition domain. Evaluation at one recovers the logarithm. -/
theorem logarithm_on_local_exp (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ n : ℕ, ‖(n : L)‖ ≤ 1)
    (i : P →+ G) (exp : V → G) (hzero : exp 0 = 0)
    (hadd : ∀ᶠ z in 𝓝 (0 : V × V), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (t : G → W) (ht : t 0 = 0) (T : V →L[L] W)
    (hder : HasFDerivAt (t ∘ exp) T 0) (log : P →+ W)
    (hnorm : ∀ x, ParameterLimit (K := L) p (t ∘ i) x (log x)) :
    ∀ᶠ z in 𝓝 (0 : V), ∀ x : P, i x = exp z → log x = T z := by
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff.mp hadd
  filter_upwards [Metric.ball_mem_nhds (0 : V) (half_pos hr)] with z hz
  intro x hx
  have hz' : ‖z‖ < r / 2 := by simpa [Metric.mem_ball] using hz
  have small (u : L) (hu : ‖u‖ < 2) : ‖u • z‖ < r := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg z)).trans_lt (by linarith)
  have hd : HasDerivAt ((t ∘ exp) ∘ (fun u : L => u • z)) (T z) 0 := by
    have hline : HasDerivAt (fun u : L => u • z) z 0 := by
      simpa using (hasDerivAt_id' (0 : L)).smul_const z
    have hd' : HasFDerivAt (t ∘ exp) T ((0 : L) • z) := by simpa using hder
    exact hd'.comp_hasDerivAt (0 : L) hline
  have hcurve (u v : L) (hu : ‖u‖ < 2) (hv : ‖v‖ < 2) :
      exp ((u + v) • z) = exp (u • z) + exp (v • z) := by
    rw [add_smul]
    have hdist : dist (u • z, v • z) (0 : V × V) < r := by
      rw [dist_zero_right, Prod.norm_def]
      exact max_lt (small u hu) (small v hv)
    exact ha hdist
  simpa only [one_smul] using
    logarithm_on_ambient_curve p hp hc integral i t log hnorm
      (fun u : L => exp (u • z)) (T z) (by simp [hzero, ht]) hd 2
      (by norm_num) hcurve 1 (by simp) x (by simpa using hx)

end Q484.Geometry
