import Q484.Crystal.TraceCurveValuations
import Q484.Crystal.Chord
import Q484.Signed.SigmaLaurentLong

namespace Q484.Signed
open Q484.Crystal PowerSeries WeierstrassCurve.Affine

variable {K : Type*} [Field K]

private theorem ray_sub {x y : LaurentSeries K} {a b : K}
    (h : traceExpansion x a) (k : traceExpansion y b) : traceExpansion (x-y) (a-b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u-v,map_sub _ _ _,map_sub _ _ _⟩

private theorem ray_mul {x y : LaurentSeries K} {a b : K}
    (h : traceExpansion x a) (k : traceExpansion y b) : traceExpansion (x*y) (a*b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u*v,map_mul _ _ _,map_mul _ _ _⟩

private theorem ray_cancel {x y : LaurentSeries K} {a b : K}
    (h : traceExpansion (x*y) (a*b)) (k : traceExpansion y b) (nb : b ≠ 0) :
    traceExpansion x a := by
  obtain ⟨v,hv,cv⟩ := k
  have hu : IsUnit v := isUnit_iff_constantCoeff.mpr (by rw [cv]; exact isUnit_iff_ne_zero.mpr nb)
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  obtain ⟨u,eu,cu⟩ := h
  refine ⟨u*w,?_,?_⟩
  · rw [map_mul,eu,← hv,mul_assoc,← map_mul,hw,map_one,mul_one]
  · rw [map_mul,cu,← cv,mul_assoc,← map_mul,hw,map_one,mul_one]

private theorem ray_ne {x : LaurentSeries K} {a : K} (h : traceExpansion x a) (ha : a ≠ 0) :
    x ≠ 0 := by
  obtain ⟨u,eu,cu⟩ := h
  intro e
  have z := IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    ((eu.trans e).trans (map_zero _).symm)
  exact ha (cu.symm.trans (by rw [z,map_zero]))

private theorem ray_order {x : LaurentSeries K} {a : K} (n : ℕ)
    (h : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^n)*x) a)
    (ha : a ≠ 0) : x.order = -(n : ℤ) := by
  have hn := ray_ne h ha
  obtain ⟨u,eu,cu⟩ := h
  have ou := sigma_laurent_order_of_coeff u 0
    (by rw [coeff_zero_eq_constantCoeff,cu]; exact ha) (by omega)
  have ot := sigma_laurent_order_of_coeff (X^n : PowerSeries K) n
    (by simp) (by intro i hi; simp [coeff_X_pow,hi.ne,hi.ne'])
  rw [eu,HahnSeries.order_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),ot] at ou
  omega

private theorem ray_distinct (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hsum : a+b ≠ 0) : a⁻¹^2-b⁻¹^2 ≠ 0 := by
  intro h
  have e : (a-b)*(a+b) = 0 := by
    linear_combination (norm := (field_simp; ring)) -(a^2*b^2)*h
  exact mul_ne_zero (sub_ne_zero.mpr hab) hsum e

set_option maxHeartbeats 1400000 in
private theorem ray_constants (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hsum : a+b ≠ 0) :
    (-a⁻¹^3 - -b⁻¹^3)*(-a⁻¹^3 - -b⁻¹^3) -
      ((a⁻¹^2+b⁻¹^2)*(a⁻¹^2-b⁻¹^2))*(a⁻¹^2-b⁻¹^2) =
      (a+b)⁻¹^2 * ((a⁻¹^2-b⁻¹^2)*(a⁻¹^2-b⁻¹^2)) ∧
    (-a⁻¹^3 - -b⁻¹^3)*(a⁻¹^2-(a+b)⁻¹^2) - (-a⁻¹^3)*(a⁻¹^2-b⁻¹^2) =
      (-(a+b)⁻¹^3)*(a⁻¹^2-b⁻¹^2) := by
  constructor <;> field_simp <;> ring

private theorem ray_regular_constant (a : K) :
    traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^2) *
      algebraMap K (LaurentSeries K) a) 0 := by
  refine ⟨X^2*C a,?_,by simp⟩
  rw [map_mul]
  congr 1

private theorem ray_add {x y : LaurentSeries K} {a b : K}
    (h : traceExpansion x a) (k : traceExpansion y b) : traceExpansion (x+y) (a+b) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u+v,map_add _ _ _,map_add _ _ _⟩

set_option maxHeartbeats 2600000 in
theorem sigma_ray_chord [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (a b : Kˣ)
    (hab : (a : K) ≠ (b : K)) (hsum : (a : K)+(b : K) ≠ 0)
    (x y u v : LaurentSeries K)
    (eq : y^2 = x^3 + algebraMap K (LaurentSeries K) E.a₂*x^2 +
      algebraMap K (LaurentSeries K) E.a₄*x + algebraMap K (LaurentSeries K) E.a₆)
    (eq' : v^2 = u^3 + algebraMap K (LaurentSeries K) E.a₂*u^2 +
      algebraMap K (LaurentSeries K) E.a₄*u + algebraMap K (LaurentSeries K) E.a₆)
    (tx : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^2)*x) ((a : K)⁻¹^2))
    (ty : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^3)*y) (-((a : K)⁻¹^3)))
    (tu : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^2)*u) ((b : K)⁻¹^2))
    (tv : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^3)*v) (-((b : K)⁻¹^3))) :
    x ≠ u ∧ ∃ r s : LaurentSeries K,
      chordEquations (E.map (algebraMap K (LaurentSeries K))) x y u v r s ∧
      (s^2 = r^3 + algebraMap K (LaurentSeries K) E.a₂*r^2 +
        algebraMap K (LaurentSeries K) E.a₄*r + algebraMap K (LaurentSeries K) E.a₆) ∧
      r.order = -2 ∧ s.order = -3 := by
  classical
  have diff := ray_sub tx tu
  have nd := ray_distinct _ _ a.ne_zero b.ne_zero hab hsum
  have nx : x ≠ u := fun e => ray_ne diff nd (by rw [e,sub_self])
  let W := (E.map (algebraMap K (LaurentSeries K))).toAffine
  haveI : W.IsElliptic := by
    constructor
    change IsUnit (E.map (algebraMap K (LaurentSeries K))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  have px : W.Nonsingular x y := by
    apply W.equation_iff_nonsingular.mp
    rw [equation_iff]
    simpa only [W,WeierstrassCurve.map,WeierstrassCurve.toAffine,h1,h3,map_zero,zero_mul,add_zero] using eq
  have pu : W.Nonsingular u v := by
    apply W.equation_iff_nonsingular.mp
    rw [equation_iff]
    simpa only [W,WeierstrassCurve.map,WeierstrassCurve.toAffine,h1,h3,map_zero,zero_mul,add_zero] using eq'
  obtain ⟨r,s,hr,_,ch⟩ := chord_sum_affine px pu nx
  refine ⟨nx,r,s,ch,?_,?_⟩
  · simpa only [W,WeierstrassCurve.map,WeierstrassCurve.toAffine,h1,h3,map_zero,zero_mul,add_zero]
      using (equation_iff ..).mp hr.1
  obtain ⟨e,f⟩ := ch
  simp only [W,WeierstrassCurve.map,WeierstrassCurve.toAffine,h1,h3,map_zero,zero_mul,add_zero] at e f
  obtain ⟨cr,cs⟩ := ray_constants _ _ a.ne_zero b.ne_zero hsum
  have sum := ray_add (ray_regular_constant E.a₂) (ray_add tx tu)
  rw [zero_add] at sum
  have rr := ray_sub (ray_mul (ray_sub ty tv) (ray_sub ty tv)) (ray_mul (ray_mul sum diff) diff)
  rw [cr] at rr
  let t := algebraMap (PowerSeries K) (LaurentSeries K) X
  have tr : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^2)*r)
      (((a : K)+(b : K))⁻¹^2) := by
    refine ray_cancel ?_ (ray_mul diff diff) (mul_ne_zero nd nd)
    convert rr using 1
    simp only [map_pow]
    linear_combination t^6 * e
  have ss := ray_sub (ray_mul (ray_sub ty tv) (ray_sub tx tr)) (ray_mul ty diff)
  rw [cs] at ss
  have ts : traceExpansion (algebraMap (PowerSeries K) (LaurentSeries K) (X^3)*s)
      (-(((a : K)+(b : K))⁻¹^3)) := by
    refine ray_cancel ?_ diff nd
    convert ss using 1
    simp only [map_pow]
    linear_combination t^5 * f
  exact ⟨ray_order 2 tr (pow_ne_zero _ (inv_ne_zero hsum)),
    ray_order 3 ts (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hsum)))⟩

end Q484.Signed

