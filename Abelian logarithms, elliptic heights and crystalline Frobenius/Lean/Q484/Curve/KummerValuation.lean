import Q484.Curve.KummerSecond

namespace Q484.Curve
open scoped WithZero
noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

/-- A pole gives three equal orders, an integral nonunit gives just one.
The order of a zero factor is handled by the exceptional Kummer value below. -/
theorem cubicFactorEven {a b c y : K} (hb : v b = 1) (hc : v c = 1)
    (he : y^2 = a * (a+b) * (a+c)) : Even (WithZero.log (v a)) := by
  by_cases ha : v a = 1
  · rw [ha, WithZero.log_one]
    exact ⟨0, by simp⟩
  have hv := congrArg v he
  rw [map_pow, map_mul, map_mul,
    v.map_add_of_distinct_val (show v a ≠ v b by rwa [hb]),
    v.map_add_of_distinct_val (show v a ≠ v c by rwa [hc]), hb, hc] at hv
  rcases lt_or_gt_of_ne ha with h | h
  · rw [max_eq_right h.le, mul_one, mul_one] at hv
    rw [← hv, WithZero.log_pow, two_nsmul]
    exact ⟨_, rfl⟩
  · rw [max_eq_left h.le, ← sq, ← pow_succ] at hv
    have ht := congrArg WithZero.log hv
    rw [WithZero.log_pow, WithZero.log_pow, nsmul_eq_mul, nsmul_eq_mul] at ht
    norm_num at ht
    exact ⟨WithZero.log (v y) - WithZero.log (v a), by omega⟩

variable [CharZero K] [DecidableEq K]

omit [CharZero K] in
theorem firstOddOrder {x y : K} (h : (descentCurve K).Nonsingular x y) :
    Even (WithZero.log (v (kummerUnit x : K))) := by
  by_cases hx : x = 0
  · simp [kummerUnit, hx, v.map_neg]
  rw [kummerUnit, dite_eq_right hx, Units.val_mk0]
  apply cubicFactorEven v (b := -1) (c := 1) (y := y) (by simp) (map_one v)
  rw [(descentCurveEquation x y).mp h.1]
  ring

theorem secondOddOrder (h2 : v (2 : K) = 1) {x y : K}
    (h : (descentCurve K).Nonsingular x y) :
    Even (WithZero.log (v (secondUnit (x-1) : K))) := by
  by_cases hx : x-1 = 0
  · simp [secondUnit, hx, h2]
  rw [secondUnit, dite_eq_right hx, Units.val_mk0]
  apply cubicFactorEven v (b := 1) (c := 2) (y := y) (map_one v) h2
  rw [(descentCurveEquation x y).mp h.1]
  ring

omit [CharZero K] [DecidableEq K] in
/-- Parity is unchanged upon changing the representative of a square class. -/
theorem orderEven_transfer {u w : Kˣ} (he : unitProjection K u = unitProjection K w)
    (hw : Even (WithZero.log (v (w : K)))) : Even (WithZero.log (v (u : K))) := by
  obtain ⟨z,hz⟩ := unitProjection_kernel (u * w) (by rw [map_mul, he, ← sq, unitClasses_expTwo])
  rw [Units.val_mul, ← sq] at hz
  have hval := congrArg v hz
  rw [map_mul, map_pow] at hval
  have hl := congrArg WithZero.log hval
  rw [WithZero.log_mul (by simp) (by simp), WithZero.log_pow, two_nsmul] at hl
  obtain ⟨b,hb⟩ := hw
  exact ⟨WithZero.log (v z) - b, by omega⟩

theorem kummerValuation (h2 : v (2 : K) = 1) (P : (descentCurve K).Point)
    (u : Kˣ) (hu : (unitProjection K u).toAdd = kummerFirst K P ∨
      (unitProjection K u).toAdd = kummerSecond K P) :
    Even (WithZero.log (v (u : K))) := by
  cases P with
  | zero =>
    have he : unitProjection K u = unitProjection K 1 := by
      rw [map_one]
      rcases hu with h | h <;> exact congrArg Multiplicative.ofAdd h
    exact orderEven_transfer v he (by simp)
  | some x y h =>
    rcases hu with e | e
    · exact orderEven_transfer v (w := kummerUnit x) (congrArg Multiplicative.ofAdd e)
        (firstOddOrder v h)
    · exact orderEven_transfer v (w := secondUnit (x-1)) (congrArg Multiplicative.ofAdd e)
        (secondOddOrder v h2 h)

end
end Q484.Curve

