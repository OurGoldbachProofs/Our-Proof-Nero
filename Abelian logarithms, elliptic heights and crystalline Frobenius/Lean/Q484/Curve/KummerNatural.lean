import Q484.Curve.KummerSecond

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K F : Type*} [Field K] [Field F] [CharZero K] [CharZero F]
    [DecidableEq K] [DecidableEq F] (ι : K →+* F)

def unitClassMap : UnitClasses K →ₗ[ZMod 2] UnitClasses F :=
  onModTwo (Units.map ι.toMonoidHom).toAdditive

omit [CharZero K] [CharZero F] [DecidableEq K] [DecidableEq F] in
theorem unitClassMap_mk (u : Kˣ) :
    unitClassMap ι (unitProjection K u).toAdd =
      (unitProjection F (Units.map ι.toMonoidHom u)).toAdd := rfl

omit [DecidableEq K] [DecidableEq F] in
theorem descentNonsingularMap {x y : K} (h : (descentCurve K).Nonsingular x y) :
    (descentCurve F).Nonsingular (ι x) (ι y) := by
  apply equation_iff_nonsingular.mp
  apply (descentCurveEquation _ _).mpr
  simpa using congrArg ι ((descentCurveEquation _ _).mp h.1)

def descentPointFun : (descentCurve K).Point → (descentCurve F).Point
  | .zero => .zero
  | .some x y h => .some (ι x) (ι y) (descentNonsingularMap ι h)

theorem descentSlopeMap (x u y v : K) :
    ι ((descentCurve K).slope x u y v) =
      (descentCurve F).slope (ι x) (ι u) (ι y) (ι v) := by
  have ev : ι y = -ι v ↔ y = -v := by rw [← map_neg, ι.injective.eq_iff]
  simp [WeierstrassCurve.Affine.slope, negY, descentCurve,
    ev, ι.injective.eq_iff, apply_ite ι, map_ofNat]

def descentPointMap : (descentCurve K).Point →+ (descentCurve F).Point where
  toFun := descentPointFun ι
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · exact (add_zero _).symm
    have hn : ι ((descentCurve K).negY u v) = (descentCurve F).negY (ι u) (ι v) := by
      simp [negY, descentCurve]
    change _ = Point.some _ _ (descentNonsingularMap ι h) +
      Point.some _ _ (descentNonsingularMap ι k)
    by_cases he : x = u ∧ y = (descentCurve K).negY u v
    · rw [Point.add_of_Y_eq he.1 he.2, Point.add_of_Y_eq (congrArg ι he.1)
        ((congrArg ι he.2).trans hn)]
      rfl
    · have ne : ¬ (ι x = ι u ∧ ι y = (descentCurve F).negY (ι u) (ι v)) := by
        rwa [← hn, ι.injective.eq_iff, ι.injective.eq_iff]
      rw [Point.add_some he, Point.add_some ne, descentPointFun, Point.some.injEq]
      have hs := descentSlopeMap ι x u y v
      simp only [addY, negAddY, negY, addX, map_neg, map_sub, map_add,
        map_mul, map_pow, hs]
      simp [descentCurve]

theorem descentPointMap_some {x y : K} (h : (descentCurve K).Nonsingular x y) :
    descentPointMap ι (.some x y h) = .some (ι x) (ι y) (descentNonsingularMap ι h) := rfl

theorem kummerFirst_natural (a : ModTwo (descentCurve K).Point) :
    kummerFirstModTwo F (onModTwo (descentPointMap ι) a) =
      unitClassMap ι (kummerFirstModTwo K a) := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [onModTwo_mk, kummerFirstModTwo_mk, kummerFirstModTwo_mk]
  cases P with
  | zero => exact (map_zero (unitClassMap ι)).symm
  | some x y h =>
    change (unitProjection F (kummerUnit (ι x))).toAdd =
      unitClassMap ι (unitProjection K (kummerUnit x)).toAdd
    rw [unitClassMap_mk]
    have e : kummerUnit (ι x) = Units.map ι.toMonoidHom (kummerUnit x) := by
      apply Units.ext
      change _ = ι (kummerUnit x : K)
      by_cases hx : x = 0 <;> simp [kummerUnit, hx]
    rw [e]

theorem kummerSecond_natural (a : ModTwo (descentCurve K).Point) :
    kummerSecondModTwo F (onModTwo (descentPointMap ι) a) =
      unitClassMap ι (kummerSecondModTwo K a) := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [onModTwo_mk, kummerSecondModTwo_mk, kummerSecondModTwo_mk]
  cases P with
  | zero => exact (map_zero (unitClassMap ι)).symm
  | some x y h =>
    change (unitProjection F (secondUnit (ι x - 1))).toAdd =
      unitClassMap ι (unitProjection K (secondUnit (x - 1))).toAdd
    rw [unitClassMap_mk]
    have e : secondUnit (ι x - 1) = Units.map ι.toMonoidHom (secondUnit (x - 1)) := by
      apply Units.ext
      change _ = ι (secondUnit (x - 1) : K)
      rw [← map_one ι, ← map_sub]
      generalize x - 1 = z
      by_cases hz : z = 0 <;> simp [secondUnit, hz, map_ofNat]
    rw [e]

theorem descentPointMap_comp {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (σ : F →+* L) (P : (descentCurve K).Point) :
    descentPointMap σ (descentPointMap ι P) = descentPointMap (σ.comp ι) P := by
  cases P <;> rfl

theorem descentPointMap_id (P : (descentCurve K).Point) :
    descentPointMap (RingHom.id K) P = P := by
  cases P <;> rfl

omit [CharZero K] [CharZero F] [DecidableEq K] [DecidableEq F] in
theorem unitClassMap_comp {L : Type*} [Field L] (σ : F →+* L) (a : UnitClasses K) :
    unitClassMap σ (unitClassMap ι a) = unitClassMap (σ.comp ι) a := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
  rfl

omit [CharZero K] [DecidableEq K] in
theorem unitClassMap_id (a : UnitClasses K) :
    unitClassMap (RingHom.id K) a = a := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
  rfl

end
end Q484.Curve
