import Q484.Stopping.Graph

namespace Q484.Stopping

variable {K U A B : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- L1246. A representative of a nonzero quotient kernel vector can be
corrected by a vector in the intersection to kill its projection. -/
theorem graph_kernel_of_not_injective (u : U →ₗ[K] A) (v : U →ₗ[K] B)
    (f : B →ₗ[K] A) (T : (U ⧸ LinearMap.ker v) →ₗ[K] (A ⧸ (LinearMap.ker v).map u))
    (hT : ∀ x, T ((LinearMap.ker v).mkQ x) =
      ((LinearMap.ker v).map u).mkQ (graphProjection f (u x, v x)))
    (hn : ¬ Function.Injective T) :
    ∃ x : U, x ≠ 0 ∧ graphProjection f (u x, v x) = 0 := by
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a, b, he, hne⟩ := hn
  obtain ⟨x, hx⟩ := (LinearMap.ker v).mkQ_surjective (a - b)
  have hzero : ((LinearMap.ker v).map u).mkQ (graphProjection f (u x, v x)) = 0 := by
    rw [← hT, hx, map_sub, he, sub_self]
  obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
  refine ⟨x - y, ?_, ?_⟩
  · intro h
    apply hne
    rw [← sub_eq_zero, ← hx, sub_eq_zero.mp h]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  · change v y = 0 at hy
    change u y = u x - f (v x) at hyx
    change u (x - y) - f (v (x - y)) = 0
    rw [map_sub, map_sub, hy, sub_zero, hyx, sub_sub_cancel, sub_self]

end Q484.Stopping
