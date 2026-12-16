import Mathlib

namespace Q484.Crystal

open Polynomial

theorem model_factor {k S L ι : Type*} [CommRing k] [CommRing S] [CommRing L]
    [Algebra k[X] S] [Algebra k[X] L] (g : S →ₐ[k[X]] L)
    (B : Subalgebra k[X] L) (c : ι → S)
    (hc : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap k[X] S) c))
    (hin : ∀ i, g (c i) ∈ B) :
    ∃ φ : S →ₐ[k[X]] B, B.val.comp φ = g := by
  have hall (s : S) : g s ∈ B := by
    obtain ⟨p, rfl⟩ := hc s
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.eval₂Hom_C, g.commutes]
      exact B.algebraMap_mem a
    | add p q hp hq =>
      rw [map_add, map_add]
      exact B.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      apply B.mul_mem hp
      change g (MvPolynomial.aeval c (MvPolynomial.X i : MvPolynomial ι k[X])) ∈ B
      rw [MvPolynomial.aeval_X]
      exact hin i
  exact ⟨g.codRestrict B hall, rfl⟩

theorem model_generators {k B : Type*} [CommRing k] [CommRing B]
    [Algebra k[X] B] [Algebra.FiniteType k[X] B] :
    ∃ n : ℕ, ∃ c : Fin n → B,
      Function.Surjective (MvPolynomial.eval₂Hom (algebraMap k[X] B) c) := by
  classical
  obtain ⟨s, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType k[X] B)
  let e := Fintype.equivFin ↥s
  let ψ := φ.comp (MvPolynomial.renameEquiv k[X] e.symm).toAlgHom
  refine ⟨_, fun i => ψ (MvPolynomial.X i), ?_⟩
  have he : MvPolynomial.aeval (R := k[X]) (fun i => ψ (MvPolynomial.X i)) = ψ := by
    ext i
    simp
  change Function.Surjective (MvPolynomial.aeval (R := k[X]) (fun i => ψ (MvPolynomial.X i)))
  rw [he]
  exact hφ.comp (MvPolynomial.renameEquiv k[X] e.symm).surjective

end Q484.Crystal

