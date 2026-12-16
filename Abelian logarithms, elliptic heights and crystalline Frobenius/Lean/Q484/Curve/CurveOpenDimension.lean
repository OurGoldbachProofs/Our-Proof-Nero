import Q484.Curve.SchemeParameter

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Cardinal
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private theorem normalization_dimension {P R : Type} [CommRing P] [IsDomain P]
    [CommRing R] [IsDomain R] [Algebra P R] [Algebra.IsIntegral P R]
    (hi : Function.Injective (algebraMap P R)) (hd : ringKrullDim R ≤ 1) :
    ringKrullDim P ≤ 1 := by
  have hr : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simpa using hd)
  have hp : Ring.KrullDimLE 1 P := by
    apply Ring.KrullDimLE.mk₁'
    intro I hn hI
    have hk := (RingHom.injective_iff_ker_eq_bot _).mp hi
    obtain ⟨J,hJ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := R) I (hk.le.trans bot_le)
    have hj : J ≠ ⊥ := by
      intro he
      apply hn
      rw [← hc,he]
      exact hk
    have := hJ.isMaximal_of_ne_bot hj
    rw [← hc]
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := P) J
  simpa using Ring.krullDimLE_iff.mp hp

private theorem curve_algebraic_trdeg (F P R : Type) [Field F] [CommRing P] [IsDomain P]
    [CommRing R] [IsDomain R] [Algebra F P] [Algebra F R] [Algebra P R]
    [IsScalarTower F P R] [FaithfulSMul P R] [Algebra.IsAlgebraic P R] :
    Algebra.trdeg F R = Algebra.trdeg F P := by
  rw [← trdeg_add_eq F P (A := R),trdeg_eq_zero (R := P) (A := R),add_zero]

theorem curve_ring_dimension (F R : Type) [Field F] [CommRing R] [IsDomain R]
    [Algebra F R] [Algebra.FiniteType F R] (hd : ringKrullDim R ≤ 1) :
    Algebra.trdeg F (FractionRing R) ≤ 1 := by
  have hr : Algebra.trdeg F R ≤ 1 := by
    obtain ⟨n,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg F R
    let P := MvPolynomial (Fin n) F
    letI : Algebra P R := g.toRingHom.toAlgebra
    letI : Algebra.IsIntegral P R := ⟨hg⟩
    letI : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
    letI : IsScalarTower F P R := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
    have hp := normalization_dimension (P := P) hi hd
    have hn : (n : WithBot ℕ∞) ≤ 1 := by
      simpa only [ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,
        Fintype.card_fin] using
        (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := F) (Fin n)).trans hp
    have hn' : n ≤ 1 := by exact_mod_cast hn
    have : Algebra.IsAlgebraic P R := ⟨fun b => (Algebra.IsIntegral.isIntegral (R := P) b).isAlgebraic⟩
    rw [curve_algebraic_trdeg F P R]
    simpa [P] using (show (n : Cardinal.{0}) ≤ 1 by exact_mod_cast hn')
  have : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
  rw [curve_algebraic_trdeg F R (FractionRing R)]
  exact hr

theorem curve_open_dimension {F : Type} [Field F] (X : Over (Spec (.of F)))
    [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (dim : topologicalKrullDim X.left ≤ 1) (U : X.left.Opens) (hU : IsAffineOpen U)
    [Nonempty U] : Algebra.trdeg F (FractionRing Γ(X.left,U)) ≤ 1 := by
  letI : IsDomain Γ(X.left,U) := Function.Injective.isDomain
    (X.left.germToFunctionField U).hom (X.left.germToFunctionField_injective U)
  let _ := curve_section_finite U hU
  apply curve_ring_dimension
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim

end Q484.Curve
