import Q484.Local.TensorDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct ENat

namespace Q484.Local

variable {K : Type} [Field K]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem specPullbackDimension {A B : CommRingCat.{0}}
    (f : Spec A ⟶ Spec (.of K)) (g : Spec B ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback f g : Scheme.{0}) ≤ topologicalKrullDim (Spec A) +
      topologicalKrullDim (Spec B) := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  obtain ⟨ψ, rfl : Spec.map ψ = g⟩ := Spec.homEquiv.symm.surjective g
  letI : Algebra K A := φ.hom.toAlgebra
  letI : Algebra K B := ψ.hom.toAlgebra
  haveI : Algebra.FiniteType K A := show RingHom.FiniteType φ.hom from
    HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Spec.map φ))
  haveI : Algebra.FiniteType K B := show RingHom.FiniteType ψ.hom from
    HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Spec.map ψ))
  refine (Scheme.homeoOfIso (pullbackSpecIso K A B)).isInducing.topologicalKrullDim_le.trans ?_
  change topologicalKrullDim (PrimeSpectrum (A ⊗[K] B)) ≤
    topologicalKrullDim (PrimeSpectrum A) + topologicalKrullDim (PrimeSpectrum B)
  simp only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact tensorDimension K A B

theorem affinePullbackDimension {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback f g : Scheme.{0}) ≤ topologicalKrullDim X + topologicalKrullDim Y := by
  let e := asIso (pullback.map f g (X.isoSpec.inv ≫ f) (Y.isoSpec.inv ≫ g)
    X.isoSpec.hom Y.isoSpec.hom (𝟙 _) (by simp) (by simp))
  refine (Scheme.homeoOfIso e).isInducing.topologicalKrullDim_le.trans ?_
  exact (specPullbackDimension (X.isoSpec.inv ≫ f) (Y.isoSpec.inv ≫ g)).trans
    (add_le_add (Scheme.homeoOfIso X.isoSpec.symm).isInducing.topologicalKrullDim_le
      (Scheme.homeoOfIso Y.isoSpec.symm).isInducing.topologicalKrullDim_le)

theorem affineProductDimension (X Y : Over (Spec (.of K)))
    [IsAffine X.left] [IsAffine Y.left] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] :
    topologicalKrullDim (X ⨯ Y).left ≤ topologicalKrullDim X.left + topologicalKrullDim Y.left :=
  (Scheme.homeoOfIso (Over.prodLeftIsoPullback X Y)).isInducing.topologicalKrullDim_le.trans
    (affinePullbackDimension X.hom Y.hom)

theorem affineProductDimensionNat (X Y : Over (Spec (.of K)))
    [IsAffine X.left] [IsAffine Y.left] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (a b : ℕ) (hx : topologicalKrullDim X.left ≤ (a : WithBot ℕ∞))
    (hy : topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞)) :
    topologicalKrullDim (X ⨯ Y).left ≤ ((a + b : ℕ) : WithBot ℕ∞) := by
  rw [Nat.cast_add]
  exact (affineProductDimension X Y).trans (add_le_add hx hy)

end Q484.Local
