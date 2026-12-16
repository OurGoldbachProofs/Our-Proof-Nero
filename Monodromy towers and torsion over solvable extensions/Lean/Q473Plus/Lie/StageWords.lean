import Q473Plus.Lie.GeneratedStage
namespace Q473Plus.Lie
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M)

def derivedSet (S : Set M) : ℕ → Set M
  | 0 => S
  | j+1 => {z | ∃ x ∈ derivedSet S j, ∃ y ∈ derivedSet S j, B x y = z}

theorem derived_set_span (S : Set M) (j : ℕ) :
    layer B (Submodule.span R S) j ≤ Submodule.span R (derivedSet B S j) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let W := Submodule.span R (derivedSet B S (j+1))
    suffices h : Submodule.span R (derivedSet B S j) ≤ W.comap (B.flip y) from h (ih hx)
    apply Submodule.span_le.mpr
    intro a ha
    suffices h : Submodule.span R (derivedSet B S j) ≤ W.comap (B a) from h (ih hy)
    apply Submodule.span_le.mpr
    intro b hb
    change B a b ∈ Submodule.span R (derivedSet B S (j+1))
    rw [derivedSet]
    exact Submodule.subset_span ⟨a,ha,b,hb,rfl⟩

theorem derived_set_map {N S : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    (C : N →ₗ[S] N →ₗ[S] N) (f : M → N) (hf : ∀ a b, f (B a b) = C (f a) (f b))
    (U : Set M) (j : ℕ) : derivedSet C (f '' U) j = f '' derivedSet B U j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [derivedSet,ih,derivedSet]
    ext z
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨B a b,⟨a,ha,b,hb,rfl⟩,hf a b⟩
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,(hf a b).symm⟩

end Q473Plus.Lie
