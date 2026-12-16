import Q473Plus.Exact.RestrictBracket
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ_[p] V] [Module ℚ_[p] W] [Module ℤ_[p] V] [Module ℤ_[p] W]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] W]

theorem restrict_span (f : V →ₗ[ℚ_[p]] W) (inj : Function.Injective f) (X : Set W)
    (full : Submodule.span ℚ_[p] X = LinearMap.range f) :
    let M := Submodule.span ℤ_[p] X
    M ≤ LinearMap.range (f.restrictScalars ℤ_[p]) ∧
    Submodule.span ℚ_[p] ((M.comap (f.restrictScalars ℤ_[p])) : Set V) = ⊤ := by
  intro M
  have sub : M ≤ LinearMap.range (f.restrictScalars ℤ_[p]) := by
    apply Submodule.span_le.mpr
    intro x hx
    change x ∈ LinearMap.range f
    rw [← full]
    exact Submodule.subset_span hx
  refine ⟨sub,?_⟩
  let S := Submodule.span ℚ_[p] ((M.comap (f.restrictScalars ℤ_[p])) : Set V)
  have h : LinearMap.range f ≤ S.map f := by
    rw [← full]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,hy⟩ := sub (Submodule.subset_span hx)
    refine ⟨y,Submodule.subset_span ?_,hy⟩
    change f.restrictScalars ℤ_[p] y ∈ M
    rw [hy];exact Submodule.subset_span hx
  apply top_unique
  intro x _
  obtain ⟨y,hy,eq⟩ := h (LinearMap.mem_range_self f x)
  exact inj eq ▸ hy
end Q473Plus.Exact
