import Mathlib

namespace Q484.Crystal

open Polynomial

/-- Quasi-finiteness on geometric points suffices. Flatness over the
j-line is unnecessary if the affine chart already has infinitely many points. -/
theorem generic_j_of_finite_fibres {k R L : Type*} [Field k] [CommRing R]
    [Algebra k R] [Field L] [Algebra k L]
    [Infinite (R →ₐ[k] k)] (j : R) (i : R →ₐ[k] L) (hi : Function.Injective i)
    (finite : ∀ b : k, Set.Finite {φ : R →ₐ[k] k | φ j = b}) :
    Transcendental k (i j) := by
  classical
  rintro ⟨p, hp, h⟩
  have h0 : aeval j p = 0 := by
    apply hi
    rw [map_zero, ← aeval_algHom_apply]
    exact h
  have hfin := p.roots.toFinset.finite_toSet.biUnion
    (fun b _ => finite b)
  apply Set.infinite_univ (α := R →ₐ[k] k)
  apply hfin.subset
  intro φ _
  have he : aeval (φ j) p = 0 := by rw [aeval_algHom_apply, h0, map_zero]
  have hroot : φ j ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    simpa [Polynomial.IsRoot] using he
  exact Set.mem_iUnion.mpr ⟨φ j, Set.mem_iUnion.mpr ⟨hroot, rfl⟩⟩

end Q484.Crystal
