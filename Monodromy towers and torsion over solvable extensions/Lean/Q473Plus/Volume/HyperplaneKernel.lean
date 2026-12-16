import Q473Plus.Volume.BoundaryData
open Filter Topology Module
namespace Q473Plus.Volume
theorem hyperplane_kernel {k : Type} [Field k] {P H : ℕ → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, FiniteDimensional k (P i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] [∀ i, FiniteDimensional k (H i)]
    (f : ∀ i, P i →ₗ[k] H i) (scale : ℕ → ℝ) (hs : ∀ i, 0 ≤ scale i)
    {v : ℝ} (pos : 0 < v)
    (hp : Tendsto (fun i => scale i * finrank k (P i)) atTop (𝓝 v))
    (hh : Tendsto (fun i => scale i * finrank k (H i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ x : P i, x ≠ 0 ∧ f i x = 0 := by
  filter_upwards [hh.eventually_lt hp pos] with i hi
  by_contra! hn
  have inj : Function.Injective (f i) := by
    intro x y eq
    by_contra h
    exact hn (x-y) (sub_ne_zero.mpr h) (by rw [map_sub,eq,sub_self])
  exact hi.not_ge (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective inj)) (hs i))
end Q473Plus.Volume
