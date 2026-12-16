import Mathlib

namespace Q473Plus.Lie

open Filter Topology

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- One Newton step from a quadratic expansion, a Bianchi identity and
an approximate splitting on the space of residuals. -/
theorem residual_step (F : X → Y) (D : X → X →+ Y) (E : X → Y →+ Z)
    (P : Y →+ X) (Q : Z →+ Y) (quad : X → Y)
    (x : X) (V : AddSubgroup Y)
    (expansion : ∀ v, F (x - v) = F x - D x v + quad v)
    (closed : E x (F x) = 0)
    (split : D x (P (F x)) + Q (E x (F x)) - F x ∈ V)
    (small : quad (P (F x)) ∈ V) :
    F (x - P (F x)) ∈ V := by
  rw [closed, map_zero, add_zero] at split
  rw [expansion]
  exact V.add_mem (by simpa only [neg_sub] using V.neg_mem split) small

/-- Iterating the actual Newton map in a complete ultrametric space.
The two radii record the residual and the displacement separately. -/
theorem newton_limit [MetricSpace X] [IsUltrametricDist X] [CompleteSpace X]
    [MetricSpace Y] (F : X → Y) (P : Y →+ X) (x : X)
    (r : ℕ → ℝ) (hr : Antitone r) (hr0 : Tendsto r atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hf : Continuous F) (base : dist (F x) 0 ≤ a 0)
    (step : ∀ n y, dist y x ≤ r 0 → dist (F y) 0 ≤ a n →
      dist (y - P (F y)) y ≤ r n ∧ dist (F (y - P (F y))) 0 ≤ a (n+1)) :
    ∃ y, dist y x ≤ r 0 ∧ F y = 0 := by
  let u : ℕ → X := fun n => (fun z => z - P (F z))^[n] x
  have succ (n : ℕ) : u (n+1) = u n - P (F (u n)) := Function.iterate_succ_apply' _ _ _
  have nonneg : 0 ≤ r 0 := le_of_tendsto hr0 (Eventually.of_forall fun n => hr (Nat.zero_le n))
  have bounds (n : ℕ) : dist (u n) x ≤ r 0 ∧ dist (F (u n)) 0 ≤ a n := by
    induction n with
    | zero => exact ⟨by simpa [u] using nonneg, base⟩
    | succ n ih =>
      obtain ⟨hd, he⟩ := step n _ ih.1 ih.2
      rw [succ]
      exact ⟨(IsUltrametricDist.dist_triangle_max _ (u n) _).trans
        (max_le (hd.trans (hr (Nat.zero_le n))) ih.1), he⟩
  have close (i j : ℕ) (h : i ≤ j) : dist (u j) (u i) ≤ r i := by
    induction j, h using Nat.le_induction with
    | base =>
      rw [dist_self]
      exact le_of_tendsto hr0 ((eventually_ge_atTop i).mono fun _ h => hr h)
    | succ j hij ih =>
      have hd := (step j _ (bounds j).1 (bounds j).2).1
      rw [succ]
      exact (IsUltrametricDist.dist_triangle_max _ (u j) _).trans (max_le (hd.trans (hr hij)) ih)
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := (hr0.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun i hi j hj => ?_⟩
    exact lt_of_le_of_lt ((IsUltrametricDist.dist_triangle_max _ (u N) _).trans
      (max_le (close N i hi) (by rw [dist_comm]; exact close N j hj))) hN
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, le_of_tendsto (hy.dist tendsto_const_nhds)
    (Eventually.of_forall fun n => (bounds n).1), ?_⟩
  have hz : Tendsto (fun n => dist (F (u n)) 0) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (bounds n).2) ha
  exact dist_eq_zero.mp (tendsto_nhds_unique ((hf.continuousAt.tendsto.comp hy).dist
    tendsto_const_nhds) hz)

end Q473Plus.Lie
