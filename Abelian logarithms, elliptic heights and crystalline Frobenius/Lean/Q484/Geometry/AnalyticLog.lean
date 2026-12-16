import Q484.Geometry.Construct
import Q484.Geometry.Quadratic
import Q484.Geometry.Difference

namespace Q484.Geometry
open Filter Topology

variable {G K V : Type*} [AddCommGroup G] [NontriviallyNormedField K]
  [CharZero K] [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]
  [IsUltrametricDist V]

theorem logarithm_of_analytic_addition (t : G → V) (p : ℕ)
    (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : K)‖ ≤ 1)
    (F : V × V → V) (ha : AnalyticAt K F 0) (h0 : F 0 = 0)
    (hd : ∀ z : V × V, fderiv K F 0 z = z.1 + z.2)
    (small : ∀ W ∈ 𝓝 (0 : V), ∃ U : AddSubgroup G,
      (∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) ∧
      (∀ x ∈ U, t x ∈ W) ∧ (∀ x ∈ U, ∀ y ∈ U, t (x+y) = F (t x,t y))) :
    ∃ f : G →+ V, ∀ x, ParameterLimit (K := K) p t x (f x) := by
  obtain ⟨C, hC, hb⟩ := analytic_add_quadratic ha h0 hd
  have hpos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne')
  have hcont : Continuous (fun x : V => C * ‖x‖) := continuous_const.mul continuous_norm
  have hnear : ∀ᶠ x : V in 𝓝 0, C * ‖x‖ < ‖(p : K)‖ :=
    hcont.continuousAt.eventually
      (gt_mem_nhds (by simpa using hpos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨U, cover, hU, add⟩ := small
    ({x : V | C * ‖x‖ < ‖(p : K)‖} ∩ Metric.ball 0 r)
    (inter_mem hnear (Metric.ball_mem_nhds _ hr))
  have hs (x : G) (hx : x ∈ U) : C * ‖t x‖ ≤ ‖(p : K)‖ :=
    le_of_lt (hU x hx).1
  have hadd (x : G) (hx : x ∈ U) (y : G) (hy : y ∈ U) :
      ‖t (x+y) - (t x + t y)‖ ≤ C * (max ‖t x‖ ‖t y‖)^2 := by
    rw [add x hx y hy]
    exact hball (show (t x, t y) ∈ Metric.ball (0 : V × V) r from
      (by
        have hx0 : dist (t x) 0 < r := (hU x hx).2
        have hy0 : dist (t y) 0 < r := (hU y hy).2
        simpa only [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero] using max_lt hx0 hy0))
  have ultra (a b : V) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
    simpa [dist_eq_norm_sub] using IsUltrametricDist.dist_triangle_max (a+b) b 0
  obtain ⟨f, hf, _⟩ := construct_log t U p C hp hc hC.le
    (fun x hx => nsmul_quadratic_defect ultra integral U t hC.le hadd hx
      ((hs x hx).trans hc.le) p hp) hs hadd cover
  exact ⟨f, hf⟩

end Q484.Geometry



