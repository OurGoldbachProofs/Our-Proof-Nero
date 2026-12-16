import Q484.Geometry.Galois

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry

/-- View the target field as an algebra through the first embedding.
Normal restriction of the second embedding then gives the desired automorphism. -/
theorem base_embeddings_conjugate {K Ω : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Field Ω]
    (a b : Spec (.of Ω) ⟶ Spec (.of K)) :
    ∃ σ : K ≃ₐ[ℚ] K, a ≫ (galoisArrow σ).left = b := by
  let u : K →+* Ω := (Spec.preimage a).hom
  let v : K →+* Ω := (Spec.preimage b).hom
  letI : CharZero Ω := by
    constructor
    intro m n h
    exact Nat.cast_injective (R := K) (u.injective (by rw [map_natCast, map_natCast]; exact h))
  letI : Algebra K Ω := u.toAlgebra
  letI : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq fun r =>
    (u.toRatAlgHom.commutes r).symm
  letI : IsAlgClosure ℚ K := ⟨inferInstance, inferInstance⟩
  let σ := v.toRatAlgHom.restrictNormal' K
  refine ⟨σ, ?_⟩
  have he : CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫ Spec.preimage a = Spec.preimage b := by
    apply CommRingCat.hom_ext
    ext x
    exact v.toRatAlgHom.restrictNormal_commutes K x
  have h := congrArg Spec.map he
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage] at h
  exact h

end Q484.Rank

