import Q484.Curve.Residue
import Q484.Curve.LocalClasses

namespace Q484.Curve
open Polynomial NumberField
noncomputable section

instance descentNumberField : NumberField DescentField := by
  let : FiniteDimensional ℚ DescentField :=
    Module.finite_of_finrank_pos (by rw [descentFieldDegree]; decide)
  exact {}

abbrev DescentIntegers := 𝓞 DescentField

def integralTheta : DescentIntegers :=
  ⟨descentTheta, by
    refine ⟨descentQuintic ℤ, descentQuinticMonic ℤ, ?_⟩
    simp [descentQuintic, descentThetaRelation]⟩

theorem integralThetaRelation : integralTheta ^ 5 = integralTheta ^ 3 + 1 := by
  apply Subtype.ext
  exact descentThetaRelation

abbrev IntegersModTwo := DescentIntegers ⧸ Ideal.span {(2 : DescentIntegers)}

theorem integersModTwoCard : Nat.card IntegersModTwo = 32 := by
  change Nat.card (DescentIntegers ⧸ Ideal.span {(2 : DescentIntegers)}) = 32
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have h := Ideal.absNorm_span_natCast (S := DescentIntegers) 2
  rw [NumberField.RingOfIntegers.rank, descentFieldDegree] at h
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at h
  exact h

instance integersModTwoNontrivial : Nontrivial IntegersModTwo := by
  letI : Finite IntegersModTwo := Nat.finite_of_card_ne_zero (by rw [integersModTwoCard]; decide)
  letI := Fintype.ofFinite IntegersModTwo
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card, integersModTwoCard]
  decide

def integerOrderMap : DescentOrder →+* DescentIntegers :=
  AdjoinRoot.lift (Int.castRingHom DescentIntegers) integralTheta (f := descentQuintic ℤ)
    (by simp [descentQuintic, integralThetaRelation])

def orderToModTwo : DescentOrder →+* IntegersModTwo :=
  (Ideal.Quotient.mk (Ideal.span {(2 : DescentIntegers)})).comp integerOrderMap

def residueToIntegers : DescentResidue →+* IntegersModTwo :=
  (Ideal.Quotient.lift (RingHom.ker descentReduce) orderToModTwo (by
    intro x hx
    rw [descentReduceKer, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    change Ideal.Quotient.mk _ (integerOrderMap (2 * y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, map_mul, map_ofNat]
    exact dvd_mul_right _ _)).comp
      (RingHom.quotientKerEquivOfSurjective descentReduceSurjective).symm.toRingHom

def residueIntegerEquiv : DescentResidue ≃+* IntegersModTwo := by
  letI : Finite IntegersModTwo := Nat.finite_of_card_ne_zero (by rw [integersModTwoCard]; decide)
  exact RingEquiv.ofBijective residueToIntegers
    (residueToIntegers.injective.bijective_of_nat_card_le
      (by rw [integersModTwoCard, descentResidueCard]))

def integerReduction : DescentIntegers →+* DescentResidue :=
  residueIntegerEquiv.symm.toRingHom.comp (Ideal.Quotient.mk _)

theorem integerReductionZero (x : DescentIntegers) :
    integerReduction x = 0 ↔ 2 ∣ x := by
  change residueIntegerEquiv.symm (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ residueIntegerEquiv.symm.injective,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

abbrev IntegersModFour := DescentIntegers ⧸ Ideal.span {(4 : DescentIntegers)}

def reduceFour : DescentIntegers →+* IntegersModFour := Ideal.Quotient.mk _

theorem reduceFourZero (x : DescentIntegers) : reduceFour x = 0 ↔ 4 ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def reduceFourToTwo : IntegersModFour →+* DescentResidue :=
  Ideal.Quotient.lift _ integerReduction (by
    intro x hx
    rw [integerReductionZero]
    exact dvd_trans (show (2 : DescentIntegers) ∣ 4 from ⟨2, by norm_num⟩)
      (Ideal.mem_span_singleton.mp hx))

theorem reduceFourToTwoZero (x : DescentIntegers) :
    reduceFourToTwo (reduceFour x) = 0 ↔ 2 ∣ x := integerReductionZero x

theorem integerClassesInjective {G : Type*} [CommGroup G]
    [Module (ZMod 2) (Additive G)]
    (cl : DescentFieldˣ →* G)
    (kerSq : ∀ u : DescentFieldˣ, cl u = 1 → IsSquare (u : DescentField))
    (coord : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] Additive G)
    (he : ∀ h : descentTheta ≠ 0,
      coord (1,0) = Additive.ofMul (cl (Units.mk0 descentTheta h)))
    (hf : ∀ h : descentTheta - 1 ≠ 0,
      coord (0,1) = Additive.ofMul (cl (Units.mk0 (descentTheta - 1) h))) :
    Function.Injective coord :=
  localClassesInjective reduceFour reduceFourToTwo descentResidueFintypeCard
    Ideal.Quotient.mk_surjective reduceFourZero reduceFourToTwoZero (by norm_num)
    integralTheta integralThetaRelation cl kerSq coord he hf

end
end Q484.Curve



