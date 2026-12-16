import Mathlib

namespace Q473Plus.Exact
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def bracketSpan (B : M →ₗ[R] M →ₗ[R] M) (L : Submodule R M) : Submodule R M :=
  Submodule.span R {z | ∃ x ∈ L, ∃ y ∈ L, B x y = z}

theorem bracketSpan_le (B : M →ₗ[R] M →ₗ[R] M) (X : Set M) (K : Submodule R M)
    (gen : ∀ x ∈ X, ∀ y ∈ X, B x y ∈ K) :
    bracketSpan B (Submodule.span R X) ≤ K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have left : Submodule.span R X ≤ K.comap (B.flip y) := by
    apply Submodule.span_le.mpr
    intro u hu
    have right : Submodule.span R X ≤ K.comap (B u) :=
      Submodule.span_le.mpr (fun v hv => gen u hu v hv)
    exact right hy
  exact left hx

theorem exactBracket (B : M →ₗ[R] M →ₗ[R] M) (X Y : Set M) (I : Ideal R)
    (small : I ≤ Ring.jacobson R)
    (fg : (bracketSpan B (Submodule.span R X)).FG)
    (upper : ∀ z ∈ Y, z ∈ bracketSpan B (Submodule.span R X))
    (error : ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ Y,
      B x y - z ∈ I • bracketSpan B (Submodule.span R X)) :
    Submodule.span R Y = bracketSpan B (Submodule.span R X) := by
  refine le_antisymm (Submodule.span_le.mpr upper) ?_
  apply Submodule.le_of_le_smul_of_le_jacobson fg small
  apply bracketSpan_le
  intro x hx y hy
  obtain ⟨z,hz,h⟩ := error x hx y hy
  exact Submodule.mem_sup.mpr ⟨z,Submodule.subset_span hz,B x y - z,h,by abel⟩

theorem bracketMap (B : M →ₗ[R] M →ₗ[R] M) (L : Submodule R M)
    (D E : M →ₗ[R] M) (h : ∀ x y, B (D x) (D y) = E (B x y)) :
    bracketSpan B (L.map D) = (bracketSpan B L).map E := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨B x y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,(h x y).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Submodule.subset_span ⟨D x,⟨x,hx,rfl⟩,D y,⟨y,hy,rfl⟩,h x y⟩

end Q473Plus.Exact
