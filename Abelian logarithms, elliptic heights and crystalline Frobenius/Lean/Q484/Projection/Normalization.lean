import Mathlib.RingTheory.NoetherNormalization

namespace Q484.Projection

theorem exists_normalization (F B : Type) [Field F] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra.FiniteType F B] :
    ∃ (d : ℕ) (_ : Algebra (MvPolynomial (Fin d) F) B),
      IsScalarTower F (MvPolynomial (Fin d) F) B ∧
      FaithfulSMul (MvPolynomial (Fin d) F) B ∧ Module.Finite (MvPolynomial (Fin d) F) B := by
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg F B
  let : Algebra (MvPolynomial (Fin d) F) B := g.toRingHom.toAlgebra
  refine ⟨d, inferInstance, ?_, ?_, hfin⟩
  · exact IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  · exact (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj

end Q484.Projection
