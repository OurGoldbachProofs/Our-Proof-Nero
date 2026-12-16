import Q484.Geometry.EtaleSimple

namespace Q484.Geometry

variable (K : Type) [Field K] [IsAlgClosed K]
  {S : Type} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
  {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- A proper image in a finite module lies in a maximal submodule.
The resulting simple quotient gives a closed-point functional. -/
theorem surjective_of_field_duals [Module.Finite S N] (f : M →ₗ[S] N)
    (hf : ∀ φ : S →ₐ[K] K, letI := φ.toAlgebra;
      Function.Injective (fun g : N →ₗ[S] K => g.comp f)) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨P, hP, hp⟩ := (eq_top_or_exists_le_coatom (LinearMap.range f)).resolve_left h
  have hs : IsSimpleModule S (N ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
  obtain ⟨φ, hφ⟩ := simple_field_map K (S := S) (N ⧸ P)
  let := φ.toAlgebra
  obtain ⟨g, hg⟩ := hφ
  have hz : g.comp P.mkQ = 0 := by
    apply hf φ
    ext m
    have hm : P.mkQ (f m) = 0 := Submodule.Quotient.mk_eq_zero P |>.mpr (hp ⟨m, rfl⟩)
    change g (P.mkQ (f m)) = 0
    rw [hm, map_zero]
  apply hg
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := P.mkQ_surjective x
  exact DFunLike.congr_fun hz y

/-- The dual tests first force surjectivity of the original map and then
surjectivity of its projective splitting. -/
theorem etale_module [Module.Finite S M] [Module.Finite S N] [Module.Projective S N]
    (f : M →ₗ[S] N)
    (hf : ∀ φ : S →ₐ[K] K, letI := φ.toAlgebra;
      Function.Bijective (fun g : N →ₗ[S] K => g.comp f)) :
    Function.Bijective f := by
  have onto := surjective_of_field_duals K f (fun φ => (hf φ).1)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f
    (LinearMap.id : N →ₗ[S] N) onto
  have split (x : N) : f (s x) = x := DFunLike.congr_fun hs x
  have surj : Function.Surjective s := by
    apply surjective_of_field_duals K s
    intro φ
    let := φ.toAlgebra
    intro a b hab
    obtain ⟨u, rfl⟩ := (hf φ).2 a
    obtain ⟨v, rfl⟩ := (hf φ).2 b
    have huv : u = v := by
      ext x
      have he : u (f (s x)) = v (f (s x)) := DFunLike.congr_fun hab x
      rwa [split] at he
    rw [huv]
  refine ⟨?_, onto⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := surj x
  obtain ⟨b, rfl⟩ := surj y
  rw [split, split] at hxy
  exact congrArg s hxy

end Q484.Geometry
