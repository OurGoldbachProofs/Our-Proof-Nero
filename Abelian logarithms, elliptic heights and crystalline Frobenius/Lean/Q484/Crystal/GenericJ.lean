import Q484.Crystal.ModularFixed

namespace Q484.Crystal

/-- On a nonempty affine chart flat over the affine j-line, the generic
j remains transcendental under any embedding into a field. -/
theorem generic_j_transcendental {k R L : Type*} [Field k] [CommRing R] [Nontrivial R]
    [Field L] [Algebra k R] [Algebra (Polynomial k) R] [Module.Flat (Polynomial k) R]
    [Algebra k L] [IsScalarTower k (Polynomial k) R]
    (f : R →ₐ[k] L) (hf : Function.Injective f) :
    Transcendental k (f (algebraMap (Polynomial k) R Polynomial.X)) := by
  let g : Polynomial k →ₐ[k] L := f.comp (IsScalarTower.toAlgHom k (Polynomial k) R)
  have hi : Function.Injective (algebraMap (Polynomial k) R) :=
    FaithfulSMul.algebraMap_injective (Polynomial k) R
  have hg : Function.Injective g := hf.comp hi
  have he : Polynomial.aeval (f (algebraMap (Polynomial k) R Polynomial.X)) = g := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  rintro ⟨p, hp, hz⟩
  apply hp
  apply hg
  rw [← he, hz, map_zero]

/-- Endomorphisms inject after passing to a complete valued extension.
The scalar theorem for the resulting Tate curve thus descends. -/
theorem scalar_of_tate {R S : Type*} [Ring R] [Ring S]
    (base : R →+* S) (faithful : Function.Injective base)
    (scalar : ∀ s : S, ∃ n : ℤ, s = n) (r : R) : ∃ n : ℤ, r = n := by
  obtain ⟨n, hn⟩ := scalar (base r)
  exact ⟨n, faithful (by rw [map_intCast, hn])⟩

end Q484.Crystal
