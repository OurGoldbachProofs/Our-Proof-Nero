import Q484.Rank.CounterAll
import Q484.Curve.EllipticAction

namespace Q484.Rank
open WeierstrassCurve.Affine Q484.Curve
noncomputable section
variable {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 2 = 5)

private def twistX (K : Type*) [Field K] [CharZero K] (x : ℚ) : K := algebraMap ℚ K x / 5
private def twistY (y : ℚ) : K := algebraMap ℚ K y / (5*r)
private def twistS (s : ℚ) : K := algebraMap ℚ K s / r

include hr in
private theorem twist_ne : r ≠ 0 := by
  intro h
  norm_num [h] at hr

include hr in
private theorem twist_eqn (x y : ℚ) (h : counterCurve.Equation x y) :
    (descentCurve K).Equation (twistX K x) (twistY r y) := by
  rw [descentCurveEquation]
  have hx : y^2 = x^3 + -25*x := by
    simpa [equation_iff, counterCurve] using h
  have hm := congrArg (algebraMap ℚ K) hx
  simp only [map_pow, map_add, map_mul, map_neg, map_ofNat] at hm
  unfold twistX twistY
  rw [div_pow, mul_pow, hr, hm]
  ring

include hr in
private theorem twist_vert (x u y v : ℚ) :
    (twistX K x = twistX K u ∧ twistY r y = (descentCurve K).negY (twistX K u) (twistY r v)) ↔
      (x = u ∧ y = counterCurve.negY u v) := by
  have h5 : (5 : K) ≠ 0 := by norm_num
  simp only [negY, descentCurve, counterCurve, zero_mul, sub_zero, twistX, twistY,
    ← neg_div, ← map_neg, div_left_inj₀ h5, div_left_inj₀ (mul_ne_zero h5 (twist_ne r hr)),
    (algebraMap ℚ K).injective.eq_iff]

variable [DecidableEq K]
include hr in
private theorem twist_slope (x u y v : ℚ) :
    (descentCurve K).slope (twistX K x) (twistX K u) (twistY r y) (twistY r v) =
      twistS r (counterCurve.slope x u y v) := by
  have h5 : (5 : K) ≠ 0 := by norm_num
  have hn := twist_ne r hr
  simp only [WeierstrassCurve.Affine.slope, negY, descentCurve, counterCurve,
    zero_mul, mul_zero, sub_zero, add_zero, twistX, twistY, twistS,
    ← neg_div, ← map_neg, div_left_inj₀ h5, div_left_inj₀ (mul_ne_zero h5 hn),
    (algebraMap ℚ K).injective.eq_iff]
  split
  · split
    · rw [map_zero, zero_div]
    · rw [← sub_div, div_div_eq_mul_div]
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      rw [div_right_comm]
      congr 1
      field_simp
      rw [hr]
      ring
  · rw [← sub_div, ← sub_div, div_div_div_comm, map_div₀, map_sub, map_sub]
    rw [mul_div_cancel_left₀ _ h5]

omit [DecidableEq K] in
include hr in
private theorem twist_addX (x u s : ℚ) :
    twistX K (counterCurve.addX x u s) =
      (descentCurve K).addX (twistX K x) (twistX K u) (twistS r s) := by
  simp only [twistX, twistS, addX, descentCurve, counterCurve, zero_mul, add_zero,
    sub_zero, map_sub, map_pow, div_pow, hr]
  ring

omit [DecidableEq K] in
include hr in
private theorem twist_addY (x u y s : ℚ) :
    twistY r (counterCurve.addY x u y s) =
      (descentCurve K).addY (twistX K x) (twistX K u) (twistY r y) (twistS r s) := by
  simp only [twistX, twistY, twistS, addY, negY, negAddY, addX, descentCurve,
    counterCurve, zero_mul, add_zero, sub_zero, map_neg, map_add, map_mul, map_sub,
    map_pow, div_pow, hr]
  ring

private def twistPoint (hr : r ^ 2 = 5) : counterCurve.Point → (descentCurve K).Point
  | .zero => .zero
  | .some x y h => .mk (twist_eqn r hr x y h.1)

omit [DecidableEq K] in
private theorem twistPoint_some (hr : r ^ 2 = 5) (x y : ℚ) (h : counterCurve.Nonsingular x y) :
    twistPoint r hr (.some x y h) = .some (twistX K x) (twistY r y)
      (equation_iff_nonsingular.mp (twist_eqn r hr x y h.1)) := rfl

def counterTwist (hr : r ^ 2 = 5) : counterCurve.Point →+ (descentCurve K).Point where
  toFun := twistPoint r hr
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    all_goals try rfl
    rw [twistPoint_some r hr x y h, twistPoint_some r hr u v k]
    by_cases he : x = u ∧ y = counterCurve.negY u v
    · have ht := (twist_vert r hr x u y v).mpr he
      rw [Point.add_of_Y_eq he.1 he.2, Point.add_of_Y_eq ht.1 ht.2]
      rfl
    · have ht := mt (twist_vert r hr x u y v).mp he
      rw [Point.add_some he, Point.add_some ht, twistPoint_some, Point.some.injEq]
      rw [twist_slope r hr, twist_addX r hr, twist_addY r hr]
      exact ⟨rfl,rfl⟩

theorem counterTwist_injective (hr : r ^ 2 = 5) : Function.Injective (counterTwist r hr) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x,y,h⟩) he
  · rfl
  · change twistPoint r hr (.some x y h) = .zero at he
    rw [twistPoint_some] at he
    contradiction

theorem counterTwist_infinite (hr : r ^ 2 = 5) (nl : CounterNagellLutz) (n : ℤ)
    (h : n • counterTwist r hr counterP = 0) : n = 0 := by
  apply counterP_infinite nl n
  apply counterTwist_injective r hr
  rw [map_zsmul, map_zero, h]

end
end Q484.Rank

