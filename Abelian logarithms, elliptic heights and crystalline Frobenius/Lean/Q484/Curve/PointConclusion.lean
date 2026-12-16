import Q484.Curve.EllipticPoints
import Q484.Curve.TraceBridge
import Q484.Curve.LocalSquare
import Q484.Curve.ResidueOrder

namespace Q484.Curve
noncomputable section

abbrev UnitClasses (K : Type*) [Field K] := ModTwo (Additive Kˣ)

variable {K : Type*} [Field K]

def unitProjection (K : Type*) [Field K] : Kˣ →* Multiplicative (UnitClasses K) where
  toFun u := Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul u))
  map_one' := by
    exact congrArg Multiplicative.ofAdd (map_zero (QuotientAddGroup.mk' (doubles (Additive Kˣ))))
  map_mul' _ _ := rfl

theorem unitProjection_kernel (u : Kˣ) (h : unitProjection K u = 1) :
    IsSquare (u : K) := by
  change (QuotientAddGroup.mk (Additive.ofMul u) : UnitClasses K) = 0 at h
  have mem : Additive.ofMul u ∈ doubles (Additive Kˣ) := by
    have e : (QuotientAddGroup.mk (0 : Additive Kˣ) : UnitClasses K) =
        QuotientAddGroup.mk (Additive.ofMul u) := h.symm
    simpa using QuotientAddGroup.eq.mp e
  obtain ⟨v,hv⟩ := mem
  change v + v = Additive.ofMul u at hv
  refine ⟨(v.toMul : K), ?_⟩
  exact congrArg (fun w : Additive Kˣ => (w.toMul : K)) hv.symm

theorem unitClasses_expTwo (g : Multiplicative (UnitClasses K)) : g^2 = 1 := by
  rw [sq]
  change g.toAdd + g.toAdd = 0
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective g.toAdd
  rw [← hv]
  change (QuotientAddGroup.mk (v + v) : UnitClasses K) = 0
  symm
  change (QuotientAddGroup.mk (0 : Additive Kˣ) : UnitClasses K) = QuotientAddGroup.mk (v + v)
  apply QuotientAddGroup.eq.mpr
  rw [neg_zero, zero_add]
  exact ⟨v,rfl⟩

def pointFirstSpan (t : K) (h : t^5 = t^3 + 1) [CharZero K] :
    (ZMod 2 × ZMod 2) →ₗ[ZMod 2] UnitClasses K :=
  (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).smulRight
    (affineClasses (unitProjection K) t (firstFactors t h).1 (firstFactors t h).2.1).1.toAdd +
  (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).smulRight
    (affineClasses (unitProjection K) (secondX t) (secondFactors t h).1
      (secondFactors t h).2.1).1.toAdd

theorem pointFirstSpan_kernel [CharZero K] (t : K) (h : t^5 = t^3 + 1)
    (a b : ZMod 2) (hz : pointFirstSpan t h (a,b) = 0) :
    IsSquare (t^a.val * (t-1)^b.val) := by
  have he : pointFirstSpan t h (1,0) =
      (unitProjection K (Units.mk0 t (firstFactors t h).1)).toAdd := by
    simp [pointFirstSpan, firstClasses (unitProjection K) t h]
  have hf : pointFirstSpan t h (0,1) =
      (unitProjection K (Units.mk0 (t-1) (firstFactors t h).2.1)).toAdd := by
    simp [pointFirstSpan, secondClasses (unitProjection K) unitClasses_expTwo t h]
  let inst : Module (ZMod 2) (Additive (Multiplicative (UnitClasses K))) :=
    modTwoModule (G := Additive Kˣ)
  exact firstCoordSquare (unitProjection K) unitProjection_kernel t h
    (pointFirstSpan t h) he hf a b hz

theorem pointFirstSpan_injective {O R F : Type*}
    [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [CharZero K] [Algebra O K] [IsFractionRing O K] [CommRing R]
    [Field F] [Fintype F] (q : O →+* R) (ρ : R →+* F) (card : Fintype.card F = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0) (t : O) (ht : t^5 = t^3 + 1)
    (h : (algebraMap O K t)^5 = (algebraMap O K t)^3 + 1) :
    Function.Injective (pointFirstSpan (algebraMap O K t) h) :=
  localFirstInjective K q ρ card surj four two nz t ht _ (pointFirstSpan_kernel _ h)

theorem descentFirstSpanInjective :
    Function.Injective (pointFirstSpan descentTheta descentThetaRelation) :=
  pointFirstSpan_injective (K := DescentField) reduceFour reduceFourToTwo
    descentResidueFintypeCard Ideal.Quotient.mk_surjective reduceFourZero
    reduceFourToTwoZero (by norm_num) integralTheta integralThetaRelation descentThetaRelation

theorem ellipticFirstSpanActual :
    ∃ x y : DescentField,
      descentXY ellipticFirst = some (x, 1/x) ∧
      descentXY ellipticSecond = some (y, secondY x) ∧
      (pointFirstSpan descentTheta descentThetaRelation (1,0) =
        (descentCoordinates (unitProjection DescentField) descentFirst).1.toAdd) ∧
      (pointFirstSpan descentTheta descentThetaRelation (0,1) =
        (descentCoordinates (unitProjection DescentField) descentSecond).1.toAdd) := by
  refine ⟨descentTheta, secondX descentTheta, ellipticFirstXY, ellipticSecondXY, ?_, ?_⟩
  · simp [pointFirstSpan]
    rfl
  · simp [pointFirstSpan]
    rfl

end
end Q484.Curve
