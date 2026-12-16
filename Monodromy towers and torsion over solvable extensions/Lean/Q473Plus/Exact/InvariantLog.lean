import Q473Plus.Exact.LogLimit
import Q473Plus.Exact.Restriction
import Q473Plus.Exact.JointKernel

namespace Q473Plus.Exact
open Filter Topology NormedSpace
variable {p : ℕ} [Fact p.Prime] {A V G : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
    [AddCommGroup V] [Module ℚ_[p] V] [Group G]

def preserves (E : A →ₐ[ℚ_[p]] Module.End ℚ_[p] V) (T : Submodule ℚ_[p] V) :
    Subalgebra ℚ_[p] A where
  carrier := {a | ∀ x ∈ T, E a x ∈ T}
  add_mem' := by
    intro a b ha hb x hx
    rw [map_add,LinearMap.add_apply]
    exact T.add_mem (ha x hx) (hb x hx)
  zero_mem' := by intro x _; rw [map_zero,LinearMap.zero_apply]; exact T.zero_mem
  mul_mem' := by
    intro a b ha hb x hx
    rw [map_mul,mul_apply_eq_comp]
    exact ha _ (hb _ hx)
  one_mem' := by intro x hx; rw [map_one]; exact hx
  algebraMap_mem' := by
    intro c x hx
    rw [AlgHom.commutes]
    exact T.smul_mem c hx

theorem invariantLog [Algebra ℚ A] (E : A →ₐ[ℚ_[p]] Module.End ℚ_[p] V)
    (ρ : G →* Module.End ℚ_[p] V) (H : Subgroup G) (X : H → A)
    (small : ∀ g, X g ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (lift : ∀ g : H, E (exp (X g)) = ρ g.val)
    (T : Submodule ℚ_[p] V) :
    invariantSet (Submodule.span ℚ_[p] (Set.range fun g => E (X g))) T ↔
      stableUnder ρ H T := by
  let U := preserves E T
  have closed : IsClosed (U : Set A) := U.toSubmodule.closed_of_finiteDimensional
  constructor
  · intro h g hg
    let t : H := ⟨g,hg⟩
    have mem : X t ∈ U := h _ (Submodule.subset_span ⟨t,rfl⟩)
    have he : exp (X t) ∈ U := exp_mem (R := ℚ_[p]) closed mem
    rintro _ ⟨v,hv,rfl⟩
    change ρ t.val v ∈ T
    rw [← lift]
    exact he v hv
  · intro h
    have mem (g : H) : X g ∈ U := by
      have hg : exp (X g) ∈ U := by
        intro x hx
        rw [lift]
        exact h _ g.property ⟨x,hx,rfl⟩
      apply closed.mem_of_tendsto (padicLogLimit (small g))
      exact Eventually.of_forall fun n =>
        U.smul_mem (U.sub_mem (U.pow_mem hg (p^n)) U.one_mem) _
    intro a ha v hv
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g,rfl⟩ := ha
      exact mem g v hv
    | zero => exact T.zero_mem
    | add a b _ _ ih ik => exact T.add_mem ih ik
    | smul c a _ ih => exact T.smul_mem c ih

end Q473Plus.Exact
