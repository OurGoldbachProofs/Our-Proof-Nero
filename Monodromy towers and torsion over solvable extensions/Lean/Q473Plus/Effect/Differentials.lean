import Mathlib

namespace Q473Plus.Effect.Atlas

open KaehlerDifferential MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

private theorem etale_coordinates
    [Algebra (MvPolynomial (Fin n) k) K]
    [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] :
    ∃ b : Module.Basis (Fin n) K (KaehlerDifferential k K), ∀ i,
      D k K (algebraMap (MvPolynomial (Fin n) k) K (X i)) = b i := by
  let e := tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨((mvPolynomialBasis k (Fin n)).baseChange K).map e, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  rw [← LinearEquiv.symm_apply_eq]
  exact
    (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k (MvPolynomial (Fin n) k) K (X i))

private theorem etale_polynomial_model {S : Type*} [CommRing S] [Algebra k S]
    [Algebra S K] [IsScalarTower k S K] [Algebra.FormallyEtale S K]
    (e : MvPolynomial (Fin n) k ≃ₐ[k] S) :
    ∃ b : Module.Basis (Fin n) K (KaehlerDifferential k K), ∀ i,
      D k K (algebraMap S K (e (X i))) = b i := by
  let : Algebra (MvPolynomial (Fin n) k) S := e.toRingEquiv.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin n) k) K :=
    ((algebraMap S K).comp e.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) k) S K := .of_algebraMap_eq' rfl
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change algebraMap k K r = algebraMap S K (e (algebraMap k _ r))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply k S K]
  let e' : MvPolynomial (Fin n) k ≃ₐ[MvPolynomial (Fin n) k] S :=
    { e.toRingEquiv with commutes' := fun _ => rfl }
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) S :=
    Algebra.FormallyEtale.of_equiv e'
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K :=
    Algebra.FormallyEtale.comp _ S _
  exact etale_coordinates (k := k) (K := K) (n := n)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem differential_basis [CharZero k] {z : Fin n → K} (hz : IsTranscendenceBasis k z) :
    ∃ b : Module.Basis (Fin n) K (KaehlerDifferential k K), ∀ i, D k K (z i) = b i := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range z)) K :=
    hz.isAlgebraic_field
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range z)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range z))
      (IntermediateField.adjoin k (Set.range z)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range z)) K :=
    Algebra.FormallyEtale.comp _ (IntermediateField.adjoin k (Set.range z)) _
  obtain ⟨b,hb⟩ := etale_polynomial_model (K := K) hz.1.aevalEquiv
  refine ⟨b, fun i => ?_⟩
  rw [← hb]
  change D k K (z i) = D k K (aeval z (X i : MvPolynomial (Fin n) k))
  rw [aeval_X]

end Q473Plus.Effect.Atlas

