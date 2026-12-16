import Q484.Curve.EllipticPoints
import Q484.Curve.TraceBridge
import Q484.Curve.KummerFirst
import Q484.Curve.KummerSecond

namespace Q484.Curve

open WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem doubleFromTangent {x y u v m : K}
    (h : (descentCurve K).Nonsingular x y)
    (eq : v^2 = u^3 - u) (nv : v ≠ 0)
    (tan : 3*u^2-1 = m*(2*v)) (hx : m^2-u-u = x)
    (hy : -(m*(x-u)+v) = y) :
    ∃ Q : (descentCurve K).Point, Q + Q = .some x y h := by
  have hn : v ≠ -v := by
    intro he
    apply nv
    exact (mul_eq_zero.mp (show (2 : K)*v = 0 by
      rw [two_mul, ← sub_neg_eq_add, ← he, sub_self])).resolve_left (by norm_num)
  have ht : ¬ (u = u ∧ v = (descentCurve K).negY u v) := by
    simp [negY, descentCurve, hn]
  have hs : (descentCurve K).slope u u v v = m := by
    simp [WeierstrassCurve.Affine.slope, descentCurve, negY, hn]
    field_simp
    linear_combination tan
  refine ⟨.some u v (equation_iff_nonsingular.mp ((descentCurveEquation _ _).mpr eq)), ?_⟩
  rw [Point.add_some ht, Point.some.injEq, hs]
  have ha : (descentCurve K).addX u u m = x := by
    simp [addX, descentCurve]
    linear_combination hx
  refine ⟨ha, ?_⟩
  rw [addY, negAddY, ha]
  simp [negY, descentCurve]
  linear_combination hy

theorem kummerHalf {x y : K} (h : (descentCurve K).Nonsingular x y)
    (hx : IsSquare x) (hm : IsSquare (x-1)) (hp : IsSquare (x+1)) :
    ∃ Q : (descentCurve K).Point, Q + Q = .some x y h := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hm
  obtain ⟨c,hc⟩ := hp
  have hy := (descentCurveEquation x y).mp h.1
  have hs : (a*b*c)^2 = (-y)^2 := by
    rw [mul_pow, mul_pow, sq a, sq b, sq c, ← ha, ← hb, ← hc, neg_sq, hy]
    ring
  obtain ⟨a,ha,hy⟩ : ∃ a : K, x = a*a ∧ a*b*c = -y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
    · exact ⟨a,ha,e⟩
    · exact ⟨-a, by simpa using ha, by rw [neg_mul, neg_mul, e, neg_neg]⟩
  have ab : a+b ≠ 0 := by
    intro e
    rw [add_eq_zero_iff_eq_neg.mp e] at ha
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination ha - hb
  have ac : a+c ≠ 0 := by
    intro e
    rw [add_eq_zero_iff_eq_neg.mp e] at ha
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination hc - ha
  have bc : b+c ≠ 0 := by
    intro e
    rw [add_eq_zero_iff_eq_neg.mp e] at hb
    apply (one_ne_zero : (1 : K) ≠ 0)
    linear_combination (hc - hb) / 2
  let u := (a+b)*(a+c)
  let v := -(a+b)*(a+c)*(b+c)
  have e₁ : u-1 = (a+b)*(b+c) := by unfold u; linear_combination hb - ha
  have e₂ : u+1 = (a+c)*(b+c) := by unfold u; linear_combination hc - ha
  apply doubleFromTangent (u := u) (v := v) (m := -(a+b+c)) h
  · rw [show u^3-u = u*(u-1)*(u+1) by ring, e₁,e₂]
    unfold u v
    ring
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ab) ac) bc
  · rw [show 3*u^2-1 = u*(u-1)+u*(u+1)+(u-1)*(u+1) by ring, e₁,e₂]
    unfold u v
    ring
  · unfold u
    linear_combination ha - hb - hc
  · unfold u v
    linear_combination (a+b+c)*ha - hy




theorem kummerPairInjective {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (f g : ModTwo (descentCurve K).Point →ₗ[ZMod 2] U)
    (first : ∀ {x y : K} (h : (descentCurve K).Nonsingular x y),
      f (QuotientAddGroup.mk (.some x y h)) = 0 → IsSquare x)
    (second : ∀ {x y : K} (h : (descentCurve K).Nonsingular x y),
      g (QuotientAddGroup.mk (.some x y h)) = 0 → IsSquare (x-1))
    (exception : ∀ (h : (descentCurve K).Nonsingular 1 0),
      g (QuotientAddGroup.mk (.some 1 0 h)) = 0 → IsSquare (2 : K)) :
    Function.Injective (f.prod g) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  change z = 0
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective z
  cases P with
  | zero => rfl
  | some x y h =>
    have hf := first h (congrArg Prod.fst (LinearMap.mem_ker.mp hz))
    have hg := second h (congrArg Prod.snd (LinearMap.mem_ker.mp hz))
    have hy := (descentCurveEquation _ _).mp h.1
    have hp : IsSquare (x+1) := by
      by_cases h0 : x = 0
      · simp [h0]
      by_cases h1 : x = 1
      · subst x
        have e : y = 0 := by simpa using hy
        subst y
        rw [one_add_one_eq_two]
        exact exception h (congrArg Prod.snd (LinearMap.mem_ker.mp hz))
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      have na : a ≠ 0 := by intro e; rw [e,zero_mul] at ha; contradiction
      have nb : b ≠ 0 := by intro e; rw [e,zero_mul] at hb; exact h1 (sub_eq_zero.mp hb)
      refine ⟨y/(a*b), ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (mul_ne_zero na nb) (mul_ne_zero na nb)),
        mul_mul_mul_comm a b a b, ← ha, ← hb, ← sq, hy]
      ring
    obtain ⟨Q,hQ⟩ := kummerHalf h hf hg hp
    apply Eq.symm
    change (QuotientAddGroup.mk (0 : (descentCurve K).Point) : ModTwo _) = _
    apply QuotientAddGroup.eq.mpr
    rw [neg_zero, zero_add]
    exact ⟨Q,hQ⟩

theorem kummerJointInjective (F : Type*) [Field F] [CharZero F] [DecidableEq F] :
    Function.Injective ((kummerFirstModTwo F).prod (kummerSecondModTwo F)) := by
  apply kummerPairInjective
  · intro x y h hz
    by_cases hx : x = 0
    · simp [hx]
    rw [kummerFirstModTwo_mk, kummerFirst_some h hx] at hz
    exact unitProjection_kernel (Units.mk0 x hx) hz
  · intro x y h hz
    by_cases hx : x - 1 = 0
    · simp [hx]
    rw [kummerSecondModTwo_mk, kummerSecond_some h hx] at hz
    exact unitProjection_kernel (Units.mk0 (x-1) hx) hz
  · intro h hz
    rw [kummerSecondModTwo_mk, kummerSecond_one h] at hz
    exact unitProjection_kernel (Units.mk0 (2 : F) (by norm_num)) hz

end Q484.Curve
