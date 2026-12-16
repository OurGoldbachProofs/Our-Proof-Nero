import Mathlib
namespace Q473Plus.Lie.Greenberg
open Polynomial
open scoped nonZeroDivisors

theorem integral_primitive (A K E : Type*) [CommRing A] [IsDomain A] [Field K] [Field E]
    [Algebra A K] [IsFractionRing A K] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] :
    ∃ z : E, ∃ M : A[X], M.Monic ∧ 0 < M.natDegree ∧
      M.map (algebraMap A K) = minpoly K z ∧ ∀ y : E, ∃ w : K[X], y = aeval z w := by
  let b := Field.powerBasisOfFiniteOfSeparable K E
  have hi : IsIntegral K b.gen := Algebra.IsIntegral.isIntegral _
  let P := minpoly K b.gen
  have hm : P.Monic := minpoly.monic hi
  let d := IsLocalization.commonDenom A⁰ P.support P.coeff
  let r := algebraMap A K (d : A)
  have hr : r ≠ 0 := (IsLocalization.map_units K d).ne_zero
  have h := IsLocalization.scaleRoots_commonDenom_mem_lifts A⁰ P
    (by rw [hm.leadingCoeff]; exact one_mem _)
  obtain ⟨M,hM,hdeg,mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h
    (by rw [Polynomial.monic_scaleRoots_iff]; exact hm)
  refine ⟨r • b.gen,M,mon,?_,?_,?_⟩
  · rw [hdeg,natDegree_scaleRoots]
    exact minpoly.natDegree_pos hi
  · rw [IsIntegrallyClosed.minpoly_smul hr hi]
    exact hM
  · intro y
    obtain ⟨w,hw⟩ := b.exists_eq_aeval' y
    refine ⟨w.comp (C r⁻¹ * X),?_⟩
    rw [aeval_comp,map_mul,aeval_C,aeval_X,← Algebra.smul_def,inv_smul_smul₀ hr]
    exact hw

end Q473Plus.Lie.Greenberg
