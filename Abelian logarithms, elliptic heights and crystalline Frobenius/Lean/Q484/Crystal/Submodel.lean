import Mathlib

namespace Q484.Crystal

open Polynomial

/-- Take the image of the polynomial presentation, without clearing
denominators. Only the subsequent specialization needs finite generation. -/
theorem coefficient_submodel (k : Type*) [Field k] {L ι : Type*} [CommRing L]
    [Algebra k[X] L] (x : ι → L) :
    ∃ B : Subalgebra k[X] L, ∃ g : B →ₐ[k[X]] L, Function.Injective g ∧
      ∃ c : ι → B, (∀ i, g (c i) = x i) ∧
        Function.Surjective (MvPolynomial.eval₂Hom (algebraMap k[X] B) c) := by
  let q : MvPolynomial ι k[X] →ₐ[k[X]] L := MvPolynomial.aeval x
  let B := q.range
  let c : ι → B := fun i => ⟨x i, MvPolynomial.X i, MvPolynomial.aeval_X x i⟩
  refine ⟨B, B.val, Subtype.val_injective, c, fun i => rfl, ?_⟩
  intro b
  obtain ⟨p, hp⟩ := b.property
  refine ⟨p, Subtype.ext ?_⟩
  have he : B.val.comp (MvPolynomial.aeval c) = q := by
    ext i
    simp only [AlgHom.comp_apply, q, MvPolynomial.aeval_X]
    rfl
  exact (DFunLike.congr_fun he p).trans hp

end Q484.Crystal
