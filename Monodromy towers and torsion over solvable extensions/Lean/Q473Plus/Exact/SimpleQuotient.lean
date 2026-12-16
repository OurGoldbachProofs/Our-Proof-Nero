import Q473Plus.Exact.Restriction
namespace Q473Plus.Exact
open Module
variable {K G V U I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U]

theorem simple_quotient (ρ : G →* Module.End K V) (σ : G →* Module.End K U)
    (f : V →ₗ[K] U) (sur : Function.Surjective f) (eq : ∀ g x, f (ρ g x) = σ g (f x))
    (W : I → Submodule K V) (cover : ⨆ i, W i = ⊤) (simple : ∀ i, simpleUnder ρ ⊤ (W i)) :
    let J := {i // (W i).map f ≠ ⊥}
    ∃ Y : J → Submodule K U, (⨆ j, Y j) = ⊤ ∧ ∀ j, simpleUnder σ ⊤ (Y j) := by
  intro J
  let Y := fun j : J => (W j.val).map f
  refine ⟨Y,?_,?_⟩
  · apply top_unique
    rw [← LinearMap.range_eq_top.mpr sur,← Submodule.map_top,← cover,Submodule.map_iSup]
    apply iSup_le
    intro i
    by_cases h : (W i).map f = ⊥
    · rw [h];exact bot_le
    exact le_iSup Y ⟨i,h⟩
  intro j
  have h := simple j.val
  refine ⟨j.property,?_,?_⟩
  · rintro g hg _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨ρ g x,h.2.1 g hg ⟨x,hx,rfl⟩,eq g x⟩
  intro T sub ne st
  let X := W j.val ⊓ T.comap f
  have nx : X ≠ ⊥ := by
    intro e
    apply ne
    apply bot_unique
    intro y hy
    obtain ⟨x,hx,rfl⟩ := sub hy
    have m : x ∈ X := ⟨hx,hy⟩
    rw [e,Submodule.mem_bot] at m
    rw [m,map_zero]
    exact Submodule.zero_mem _
  have sx : stableUnder ρ ⊤ X := by
    rintro g hg _ ⟨x,hx,rfl⟩
    refine ⟨h.2.1 g hg ⟨x,hx.1,rfl⟩,?_⟩
    change f (ρ g x) ∈ T
    rw [eq]
    exact st g hg ⟨_,hx.2,rfl⟩
  exact Submodule.map_le_iff_le_comap.mpr ((h.2.2 X inf_le_left nx sx).trans inf_le_right)
end Q473Plus.Exact
