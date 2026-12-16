import Q484.Curve.EllipticPoints
import Q484.Curve.GeometricTrace

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]


private def onXY (X Y : K → K)
    (ok : ∀ x y, (descentCurve K).Equation x y → (descentCurve K).Equation (X x) (Y y)) :
    (descentCurve K).Point → (descentCurve K).Point
  | .zero => .zero
  | .some x y h => .mk (ok x y h.1)

omit [DecidableEq K] in
private theorem onXY_some (X Y : K → K)
    (ok : ∀ x y, (descentCurve K).Equation x y → (descentCurve K).Equation (X x) (Y y))
    (x y : K) (h : (descentCurve K).Nonsingular x y) :
    onXY X Y ok (.some x y h) = .some (X x) (Y y)
      (equation_iff_nonsingular.mp (ok x y h.1)) := rfl

private def coordHom (X Y S : K → K)
    (ok : ∀ x y, (descentCurve K).Equation x y → (descentCurve K).Equation (X x) (Y y))
    (vert : ∀ x u y v, (X x = X u ∧ Y y = (descentCurve K).negY (X u) (Y v)) ↔
      (x = u ∧ y = (descentCurve K).negY u v))
    (sl : ∀ x u y v, (descentCurve K).slope (X x) (X u) (Y y) (Y v) = S ((descentCurve K).slope x u y v))
    (ax : ∀ x u s, X ((descentCurve K).addX x u s) = (descentCurve K).addX (X x) (X u) (S s))
    (ay : ∀ x u y s, Y ((descentCurve K).addY x u y s) = (descentCurve K).addY (X x) (X u) (Y y) (S s)) :
    (descentCurve K).Point →+ (descentCurve K).Point where
  toFun := onXY X Y ok
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    all_goals try rfl
    rw [onXY_some X Y ok x y h, onXY_some X Y ok u v k]
    by_cases he : x = u ∧ y = (descentCurve K).negY u v
    · have ht := (vert x u y v).mpr he
      rw [Point.add_of_Y_eq he.1 he.2, Point.add_of_Y_eq ht.1 ht.2]
      rfl
    · have ht := mt (vert x u y v).mp he
      rw [Point.add_some he, Point.add_some ht, onXY_some, Point.some.injEq]
      rw [sl, ax, ay]
      exact ⟨rfl, rfl⟩

private theorem coordHom_apply (X Y S : K → K)
    (ok : ∀ x y, (descentCurve K).Equation x y → (descentCurve K).Equation (X x) (Y y))
    (vert : ∀ x u y v, (X x = X u ∧ Y y = (descentCurve K).negY (X u) (Y v)) ↔
      (x = u ∧ y = (descentCurve K).negY u v))
    (sl : ∀ x u y v, (descentCurve K).slope (X x) (X u) (Y y) (Y v) = S ((descentCurve K).slope x u y v))
    (ax : ∀ x u s, X ((descentCurve K).addX x u s) = (descentCurve K).addX (X x) (X u) (S s))
    (ay : ∀ x u y s, Y ((descentCurve K).addY x u y s) = (descentCurve K).addY (X x) (X u) (Y y) (S s)) (P : (descentCurve K).Point) :
    coordHom X Y S ok vert sl ax ay P = onXY X Y ok P := rfl

def ellipticCM (i : K) (hi : i ^ 2 = -1) : (descentCurve K).Point →+ (descentCurve K).Point := by
  have hn : i ≠ 0 := by intro h; simp [h] at hi
  have hinv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi, neg_neg])
  refine coordHom (fun x => -x) (fun y => i*y) (fun s => -i*s) ?_ ?_ ?_ ?_ ?_
  · intro x y h
    rw [descentCurveEquation] at h ⊢
    rw [mul_pow, hi, h]
    ring
  · intro x u y v
    simp [negY, descentCurve, ← mul_neg, mul_right_inj' hn]
  · intro x u y v
    simp only [WeierstrassCurve.Affine.slope, negY, descentCurve, zero_mul, sub_zero, neg_inj,
      ← mul_neg, mul_right_inj' hn, neg_sq]
    split
    · split
      · ring
      · rw [← mul_sub, div_eq_mul_inv, mul_inv_rev, hinv, div_eq_mul_inv]
        ring
    · rw [← mul_sub, show -x - -u = -(x-u) by ring, div_neg]
      ring
  · intro x u s
    simp only [addX, descentCurve, zero_mul, mul_pow, neg_sq, hi]
    ring
  · intro x u y s
    simp only [addY, negY, negAddY, addX, descentCurve, zero_mul, mul_pow, neg_sq, hi]
    ring

def ellipticConj (c : K ≃+* K) : (descentCurve K).Point →+ (descentCurve K).Point := by
  refine coordHom c c c ?_ ?_ ?_ ?_ ?_
  · intro x y h
    rw [descentCurveEquation] at h ⊢
    simpa using congrArg c h
  · intro x u y v
    simp [negY, descentCurve, ← map_neg, c.injective.eq_iff]
  · intro x u y v
    simp only [WeierstrassCurve.Affine.slope, negY, descentCurve, zero_mul, sub_zero,
      ← map_neg, c.injective.eq_iff]
    have hthree : c 3 = 3 := by
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
    split_ifs <;> simp <;> rw [hthree]
  · intro x u s
    simp [addX, descentCurve]
  · intro x u y s
    simp [addY, negY, negAddY, addX, descentCurve]

theorem ellipticCM_square (i : K) (hi : i^2 = -1) (P : (descentCurve K).Point) :
    ellipticCM i hi (ellipticCM i hi P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ellipticCM, coordHom_apply,
      onXY_some, Point.neg_some, Point.some.injEq]
    simp [negY, descentCurve, ← mul_assoc, ← sq, hi]

theorem ellipticCM_reverse (i : K) (hi : i^2 = -1) (c : K ≃+* K)
    (hc : c i = -i) (P : (descentCurve K).Point) :
    ellipticConj c (ellipticCM i hi P) = -ellipticCM i hi (ellipticConj c P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [ellipticCM, ellipticConj, coordHom_apply,
      onXY_some, Point.neg_some, Point.some.injEq]
    simp [negY, descentCurve, hc]

theorem ellipticTrace_strict {F V : Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V]
    (Γ : AddSubgroup (geometricTrace (descentCurve K).Point))
    (i : K) (hi : i^2 = -1) (c : K ≃+* K) (hc : c i = -i)
    (p : Equiv.Perm (Fin 5))
    (fixed : ∀ x ∈ Γ, ∀ j, ellipticConj c (x.val (p j)) = x.val j)
    (T : geometricTrace (descentCurve K).Point) (hT : T ∈ Γ)
    (infinite : ∀ b : ℕ, 0 < b → b • T ≠ 0)
    (L : (descentCurve K).Point →+ V) (a : F)
    (scalar : ∀ x, L (ellipticCM i hi x) = a • L x) :
    divisionSet Γ ⊂ logPreimage Γ (traceLog L) F :=
  geometricTrace_strict Γ (ellipticCM i hi) (ellipticConj c) p
    (ellipticCM_square i hi) (ellipticCM_reverse i hi c hc) fixed T hT infinite L a scalar

end
end Q484.Curve





