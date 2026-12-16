import Q473Plus.Lie.Extension
namespace Q473Plus.Lie
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R M K V : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Field K] [AddCommGroup V] [Module K V]

theorem scalar_image (B : M →ₗ[R] M →ₗ[R] M) (f : M → Module.End K V)
    (rep : ∀ x y, f (B x y) = f x * f y - f y * f x)
    (m : ℕ) (v : V) (van : ∀ y ∈ layer B ⊤ m, f y v = 0) :
    ∃ S : LieSubalgebra K (Module.End K V),
      (∀ x, f x ∈ S) ∧
      ∀ y ∈ layer (LieAlgebra.ad K S).toLinearMap ⊤ m, y.val v = 0 := by
  let W := Submodule.span K (Set.range f)
  let C := (LieAlgebra.ad K (Module.End K V)).toLinearMap
  have closed (x y : Module.End K V) (hx : x ∈ W) (hy : y ∈ W) : ⁅x,y⁆ ∈ W := by
    suffices h : W ≤ W.comap (C.flip y) from h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    suffices h : W ≤ W.comap (C (f u)) from h hy
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change f u * f w - f w * f u ∈ W
    rw [← rep]
    exact Submodule.subset_span (Set.mem_range_self _)
  let S : LieSubalgebra K (Module.End K V) :=
    { W with lie_mem' := fun {x y} hx hy => closed x y hx hy }
  have mem (x : M) : f x ∈ S := Submodule.subset_span (Set.mem_range_self x)
  let F : M → S := fun x => ⟨f x,mem x⟩
  have top : Submodule.span K (F '' ((⊤ : Submodule R M) : Set M)) = ⊤ := by
    apply top_unique
    intro x _
    let U := Submodule.span K (F '' ((⊤ : Submodule R M) : Set M))
    have h : W ≤ U.map S.toSubmodule.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact ⟨F u,Submodule.subset_span ⟨u,Submodule.mem_top,rfl⟩,rfl⟩
    obtain ⟨y,hy,ey⟩ := h x.property
    have e : y = x := Subtype.ext ey
    exact e ▸ hy
  refine ⟨S,mem,?_⟩
  intro y hy
  rw [← top] at hy
  have ext := layer_extension B (LieAlgebra.ad K S).toLinearMap F
    (fun x y => Subtype.ext (rep x y).symm) ⊤ m hy
  clear hy
  induction ext using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact van x hx
  | zero => rfl
  | add a b _ _ ha hb =>
    change (a.val + b.val) v = 0
    rw [LinearMap.add_apply,ha,hb,add_zero]
  | smul c a _ ha =>
    change (c • a.val) v = 0
    rw [LinearMap.smul_apply,ha,smul_zero]

end Q473Plus.Lie
