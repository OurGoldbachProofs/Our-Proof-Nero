import Mathlib.RingTheory.Kaehler.TensorProduct

namespace Q484.Crystal
open TensorProduct KaehlerDifferential

variable (R S A B : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [Algebra S B] [IsScalarTower R A B] [IsScalarTower R S B]
    [Algebra.IsPushout R S A B]

/-- Affine degree-zero de Rham differential under arbitrary base change. -/
theorem kahlerChange_D (z : S ⊗[R] A) :
    tensorKaehlerEquivBase R S A B
        (TensorProduct.map (LinearMap.id : S →ₗ[R] S) (D R A).toLinearMap z) =
      D S B (Algebra.IsPushout.equiv R S A B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, show (D R A).toLinearMap a = D R A a from rfl,
      tensorKaehlerEquivBase_tmul, map_D, Algebra.IsPushout.equiv_tmul]
    rw [← Algebra.smul_def, Derivation.map_smul]

/-- The equivalence identifies exact forms in both directions, without
flatness or a choice of generators for the algebra. -/
theorem kahlerChange_exact (w : S ⊗[R] Ω[A⁄R]) :
    (∃ b : B, D S B b = tensorKaehlerEquivBase R S A B w) ↔
    ∃ z : S ⊗[R] A,
      TensorProduct.map (LinearMap.id : S →ₗ[R] S) (D R A).toLinearMap z = w := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨z, rfl⟩ := (Algebra.IsPushout.equiv R S A B).surjective b
    exact ⟨z, (tensorKaehlerEquivBase R S A B).injective
      ((kahlerChange_D R S A B z).trans hb)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, (kahlerChange_D R S A B z).symm⟩

end Q484.Crystal

