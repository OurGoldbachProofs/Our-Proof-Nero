import Q484.Curve.KummerFirst

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def secondUnit (x : K) : Kˣ :=
  if hx : x = 0 then Units.mk0 2 (by norm_num) else Units.mk0 x hx

private theorem secondUnit_val (x : K) :
    (secondUnit x : K) = if x = 0 then 2 else x := by
  by_cases h : x = 0 <;> simp [secondUnit, h]

private theorem secondUnit_product (x u w : K)
    (left : x = 0 → u*w = 2) (right : u = 0 → x*w = 2)
    (sum : w = 0 → x*u = 2) (chord : ∃ z, x*u*w = z^2) :
    ∃ z : K, ((secondUnit x * secondUnit u * secondUnit w : Kˣ) : K) = z^2 := by
  simp only [Units.val_mul, secondUnit_val]
  by_cases hx : x = 0
  · have hu : u ≠ 0 := by intro e; have ht := left hx; norm_num [e] at ht
    have hw : w ≠ 0 := by intro e; have ht := left hx; norm_num [e] at ht
    refine ⟨2, ?_⟩
    rw [if_pos hx, if_neg hu, if_neg hw, mul_assoc, left hx]
    ring
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by intro e; have ht := right hu; norm_num [e] at ht
    refine ⟨2, ?_⟩
    rw [if_neg hx, if_pos hu, if_neg hw, mul_comm x, mul_assoc, right hu]
    ring
  by_cases hw : w = 0
  · refine ⟨2, ?_⟩
    rw [if_neg hx, if_neg hu, if_pos hw, sum hw]
    ring
  rwa [if_neg hx, if_neg hu, if_neg hw]

def secondValue : (descentCurve K).Point → UnitClasses K
  | .zero => 0
  | .some x _ _ => (unitProjection K (secondUnit (x - 1))).toAdd



def kummerSecond (K : Type*) [Field K] [CharZero K] [DecidableEq K] :
    (descentCurve K).Point →+ UnitClasses K where
  toFun := secondValue
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    · exact (zero_add _).symm
    · exact (zero_add _).symm
    · exact (add_zero _).symm
    by_cases he : x = u ∧ y = (descentCurve K).negY u v
    · rw [Point.add_of_Y_eq he.1 he.2]
      change (1 : Multiplicative (UnitClasses K)) =
        unitProjection K (secondUnit (x - 1)) * unitProjection K (secondUnit (u - 1))
      rw [he.1, ← sq, unitClasses_expTwo]
    · let w := (descentCurve K).addX x u ((descentCurve K).slope x u y v)
      have ex : x - 1 = 0 ∨ u - 1 = 0 ∨ w - 1 = 0 →
          (x-1)*(u-1)+(x-1)*(w-1)+(u-1)*(w-1) = 2 := by
        intro hz
        simp only [sub_eq_zero] at hz
        have ht := kummerChord_root_exception h k he 1 (by norm_num) hz
        rw [show 3 * (1 : K)^2 - 1 = 2 by norm_num] at ht
        exact ht
      have hs := secondUnit_product (x-1) (u-1) (w-1)
        (fun e => by simpa only [e, zero_mul, zero_add] using ex (.inl e))
        (fun e => by simpa only [e, zero_mul, mul_zero, zero_add, add_zero] using ex (.inr (.inl e)))
        (fun e => by simpa only [e, mul_zero, add_zero] using ex (.inr (.inr e)))
        ⟨_, kummerChord_root h k he 1 (by norm_num)⟩
      have eq := unitProjection_square _ hs
      rw [map_mul, map_mul] at eq
      rw [Point.add_some he]
      change unitProjection K (secondUnit (w - 1)) =
        unitProjection K (secondUnit (x - 1)) * unitProjection K (secondUnit (u - 1))
      have hw := unitClasses_expTwo (unitProjection K (secondUnit (w - 1)))
      rw [sq] at hw
      exact mul_right_cancel (hw.trans eq.symm)

theorem kummerSecond_some {x y : K} (h : (descentCurve K).Nonsingular x y) (hx : x - 1 ≠ 0) :
    kummerSecond K (.some x y h) = (unitProjection K (Units.mk0 (x - 1) hx)).toAdd := by
  change (unitProjection K (secondUnit (x - 1))).toAdd = _
  rw [secondUnit, dif_neg hx]

theorem kummerSecond_one (h : (descentCurve K).Nonsingular 1 0) :
    kummerSecond K (.some 1 0 h) = (unitProjection K (Units.mk0 2 (by norm_num))).toAdd := by
  change (unitProjection K (secondUnit (1 - 1))).toAdd = _
  rw [secondUnit, dif_pos (sub_self _)]

def kummerSecondModTwo (F : Type*) [Field F] [CharZero F] [DecidableEq F] :
    ModTwo (descentCurve F).Point →ₗ[ZMod 2] UnitClasses F :=
  (QuotientAddGroup.lift (doubles (descentCurve F).Point) (kummerSecond F) (by
    rintro _ ⟨P,rfl⟩
    change kummerSecond F (P + P) = 0
    rw [map_add]
    exact (show Multiplicative.ofAdd (kummerSecond F P) *
      Multiplicative.ofAdd (kummerSecond F P) = 1 by rw [← sq, unitClasses_expTwo])
    )).toZModLinearMap 2

theorem kummerSecondModTwo_mk (P : (descentCurve K).Point) :
    kummerSecondModTwo K (QuotientAddGroup.mk P) = kummerSecond K P := rfl

theorem kummerSecond_open [DecidableEq DescentField] (p : DescentOpen) :
    kummerSecond DescentField (toDescentPoint p) =
      (descentCoordinates (unitProjection DescentField) p).2.toAdd :=
  kummerSecond_some (equation_iff_nonsingular.mp
    ((descentCurveEquation _ _).mpr p.property.1)) p.property.2.2.1


end
end Q484.Curve
