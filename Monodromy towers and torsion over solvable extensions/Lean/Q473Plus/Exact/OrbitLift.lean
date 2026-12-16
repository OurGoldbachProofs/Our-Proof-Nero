import Mathlib

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {A V G : Type*}
    [AddCommGroup A] [Module ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem orbitLift (ι : V →ₗ[ℚ_[p]] A) (inj : Function.Injective ι)
    (H : Set G) (log : G → A) (L : Submodule ℤ_[p] V)
    (span : Submodule.span ℤ_[p] (log '' H) = L.map (ι.restrictScalars ℤ_[p]))
    (full : Submodule.span ℚ_[p] (L : Set V) = ⊤) :
    ∃ X : H → V, (∀ g : H, ι (X g) = log g.val) ∧
      Submodule.span ℚ_[p] (Set.range X) = ⊤ := by
  have lift (g : H) : ∃ x, ι x = log g.val := by
    have h : log g.val ∈ L.map (ι.restrictScalars ℤ_[p]) := by
      rw [← span]
      exact Submodule.subset_span ⟨_,g.property,rfl⟩
    obtain ⟨x,_,hx⟩ := h
    exact ⟨x,hx⟩
  choose X hx using lift
  refine ⟨X,hx,top_unique ?_⟩
  rw [← full]
  apply Submodule.span_le.mpr
  intro x hxL
  let D := Submodule.span ℚ_[p] (Set.range X)
  have sub : Submodule.span ℤ_[p] (log '' H) ≤
      (D.restrictScalars ℤ_[p]).map (ι.restrictScalars ℤ_[p]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨X ⟨g,hg⟩,Submodule.subset_span ⟨_,rfl⟩,hx ⟨g,hg⟩⟩
  rw [span] at sub
  obtain ⟨y,hy,he⟩ := sub (show ι x ∈ L.map (ι.restrictScalars ℤ_[p]) from ⟨x,hxL,rfl⟩)
  exact inj he ▸ (show y ∈ D from hy)

end Q473Plus.Exact
