import Q473Plus.Exact.TailPeriod
namespace Q473Plus.Exact
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W]

theorem bracket_map_into (B : V →ₗ[R] V →ₗ[R] V) (C : W →ₗ[R] W →ₗ[R] W)
    (f : V →ₗ[R] W) (eq : ∀ x y, C (f x) (f y) = f (B x y)) (L : Submodule R V) :
    bracketSpan C (L.map f) = (bracketSpan B L).map f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨B x y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,(eq x y).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Submodule.subset_span ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,eq x y⟩

theorem restrict_bracket (B : V →ₗ[R] V →ₗ[R] V) (C : W →ₗ[R] W →ₗ[R] W)
    (f : V →ₗ[R] W) (inj : Function.Injective f) (eq : ∀ x y, C (f x) (f y) = f (B x y))
    (M : Submodule R W) (sub : M ≤ LinearMap.range f) :
    (bracketSpan C M).comap f = bracketSpan B (M.comap f) := by
  have h := bracket_map_into B C f eq (M.comap f)
  rw [Submodule.map_comap_eq_of_le sub] at h
  rw [h,Submodule.comap_map_eq_of_injective inj]
end Q473Plus.Exact
