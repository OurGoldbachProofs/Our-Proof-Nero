import Q473Plus.Exact.UniformEntry

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℤ_[p] V]

theorem frattiniLog (U H : Subgroup G) (inc : H ≤ U) (hc : IsClosed (H : Set G))
    (log : G → V)
    (frattini : ∀ K : Subgroup G, K ≤ U → IsClosed (K : Set G) →
      (∀ g ∈ U, ∃ h ∈ K, ∃ z : V, (p : ℤ_[p]) • z = log h - log g) → K = U)
    (add : ∀ g ∈ U, ∀ h ∈ U, ∃ z : V,
      (p : ℤ_[p]) • z = log (g*h) - (log g + log h))
    (span : ∀ g ∈ U, log g ∈ Submodule.span ℤ_[p] (log '' (H : Set G))) :
    H = U := by
  let P := LinearMap.range ((p : ℤ_[p]) • (LinearMap.id : V →ₗ[ℤ_[p]] V))
  refine uniformEntry (p := p) U H inc hc log P.mkQ ?_ ?_ ?_ span
  · intro K sub closed surj
    apply frattini K sub closed
    intro g hg
    obtain ⟨h,hh,e⟩ := surj g hg
    rw [← sub_eq_zero,← map_sub] at e
    exact ⟨h,hh,(Submodule.Quotient.mk_eq_zero P).mp e⟩
  · intro g hg h hh
    rw [← map_add,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (add g hg h hh)
  · intro z
    obtain ⟨x,rfl⟩ := P.mkQ_surjective z
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero P).mpr ⟨x,rfl⟩

end Q473Plus.Exact
