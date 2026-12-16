import Mathlib

namespace Q484.Tensor

open Filter Topology

abbrev ProbeStage (X : Type) := Finset X × ℕ

theorem probe_limit {X : Type} (d : X → X → ℝ)
    (m : ProbeStage X → X → X → ℝ) (C : ℝ)
    (h : ∀ i x y, x ∈ i.1 → y ∈ i.1 →
      0 ≤ d x y - m i x y ∧ (i.2 : ℝ) * (d x y - m i x y) ≤ C)
    (x y : X) : Tendsto (fun i => m i x y) atTop (𝓝 (d x y)) := by
  classical
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (({x,y}, n) : ProbeStage X)] with i hi
  have hs : ({x,y} : Finset X) ⊆ i.1 := hi.1
  obtain ⟨hnn, hb⟩ := h i x y (hs (by simp)) (hs (by simp))
  have hni : (n : ℝ) ≤ i.2 := Nat.cast_le.mpr hi.2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn]
  by_contra! he
  exact (not_le.mpr ((div_lt_iff₀ hε).mp hn))
    ((mul_le_mul hni he hε.le (Nat.cast_nonneg _)).trans hb)

end Q484.Tensor
