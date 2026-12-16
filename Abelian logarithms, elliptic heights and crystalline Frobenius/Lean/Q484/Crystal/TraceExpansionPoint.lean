import Q484.Crystal.TraceCurveValuations
import Q484.Crystal.TraceFormalLift
import Q484.Crystal.TraceTranslation

namespace Q484.Crystal
open WeierstrassCurve.Affine HahnSeries
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_expansion_point (z : LaurentSeries L) (a : L)
    (h : z - algebraMap L (LaurentSeries L) a = 0 ∨
      0 < (z - algebraMap L (LaurentSeries L) a).order) : traceExpansion z a := by
  refine ⟨PowerSeries.mk (fun n => z.coeff n), ?_, ?_⟩
  · change ((PowerSeries.mk (fun n => z.coeff n) : PowerSeries L) : LaurentSeries L) = z
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · have e : (z - algebraMap L (LaurentSeries L) a).coeff i = 0 := by
        rcases h with h | h
        · simp [h]
        exact coeff_eq_zero_of_lt_order (hi.trans h)
      rw [coeff_sub,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,
        coeff_single_of_ne (by omega),sub_zero] at e
      exact e.symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hi)]
  · have e : (z - algebraMap L (LaurentSeries L) a).coeff 0 = 0 := by
      rcases h with h | h
      · simp [h]
      exact coeff_eq_zero_of_lt_order h
    rw [coeff_sub,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,
      coeff_single_same,sub_eq_zero] at e
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,Nat.cast_zero]
    exact e

theorem trace_expansion_pair (V : WeierstrassCurve.Affine L)
    (F : V.Point → U →ₐ[L] LaurentSeries L) (u v : U)
    (x y : L) (hp : V.Nonsingular x y)
    (hu : u = algebraMap L U x ∨ 0 < (F (Point.some x y hp) (u - algebraMap L U x)).order)
    (hv : v = algebraMap L U y ∨ 0 < (F (Point.some x y hp) (v - algebraMap L U y)).order) :
    traceExpansion (F (Point.some x y hp) u) x ∧ traceExpansion (F (Point.some x y hp) v) y := by
  constructor
  · apply trace_expansion_point
    rcases hu with h | h
    · left; simp [h]
    right; simpa using h
  · apply trace_expansion_point
    rcases hv with h | h
    · left; simp [h]
    right; simpa using h

private theorem trace_expansion_compare (f : U →ₐ[L] LaurentSeries L)
    (x y z A B : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (hz : 0 ≤ (f z).order) (ha : 0 ≤ (f A).order) (hb : 0 ≤ (f B).order)
    (e : z*y = A*x+B) : f z = 0 ∨ 0 < (f z).order := by
  by_cases nz : f z = 0
  · exact Or.inl nz
  right
  by_contra! h
  have ny : f y ≠ 0 := by intro he; simp [he] at oy
  have nx : f x ≠ 0 := by intro he; simp [he] at ox
  have hax : (f A * f x).coeff (-3) = 0 := by
    by_cases na : f A = 0
    · simp [na]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul na nx]
    omega
  have hzy : (f z * f y).order = -3 := by rw [order_mul nz ny]; omega
  apply mul_ne_zero nz ny
  apply coeff_order_eq_zero.mp
  rw [hzy, ← map_mul, e, map_add, map_mul, coeff_add, hax,
    coeff_eq_zero_of_lt_order (x := f B) (by omega), zero_add]

set_option maxHeartbeats 1200000 in
private theorem trace_chord_aux (V : WeierstrassCurve.Affine U) (x y u v r s : U)
    (hx : x ≠ u) (h : V.Equation x y) (p : V.Equation u v)
    (c : chordEquations V x y u v r s) :
    (s-v)*(y-v) = -(x-u)*(r^2+r*u+u^2+V.a₂*(r+u)+V.a₄-V.a₁*v) := by
  rw [equation_iff] at h p
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination (y-v)*c.2 + (r-u)*c.1 - (x-u)*(c.1 + h - p)

set_option maxHeartbeats 1200000 in
theorem trace_expansion_chord (V : WeierstrassCurve.Affine L)
    (f : U →ₐ[L] LaurentSeries L) (x y : U) (u v : L) (r s : U)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (src : (V.map (algebraMap L U)).toAffine.Equation x y)
    (pt : V.Equation u v)
    (dst : (V.map (algebraMap L U)).toAffine.Equation r s)
    (c : chordEquations (V.map (algebraMap L U)) x y
      (algebraMap L U u) (algebraMap L U v) r s) :
    traceExpansion (f r) u ∧ traceExpansion (f s) v := by
  let R := traceRegular (fun _ : Unit => f) ∅
  have reg (z : U) : z ∈ R ↔ 0 ≤ (f z).order :=
    ⟨fun h => h () (by simp), fun h _ _ => h⟩
  let i := algebraMap L U
  have hi (a : L) : i a ∈ R := R.algebraMap_mem a
  have hn : x ≠ i u := by
    intro he
    have := (reg _).mp (hi u)
    rw [he] at ox
    omega
  have hp : (V.map i).toAffine.Equation (i u) (i v) := by
    rw [equation_iff] at pt ⊢
    simpa [WeierstrassCurve.map] using congrArg i pt
  have cs := trace_chord_aux _ x y (i u) (i v) r s hn src hp c
  rw [equation_iff] at src dst
  have hr := trace_chord_order V f x y u v r s ox oy src c
  have hs := trace_ordinate V f r s hr dst
  have mr := (reg r).mpr hr
  have ms := (reg s).mpr hs
  have compare (z : U) (a : L) (A : U) (mz : z ∈ R) (ma : A ∈ R)
      (e : (z-i a)*(y-i v) = A*(x-i u)) : traceExpansion (f z) a := by
    have eq : (z-i a)*y = A*x+((z-i a)*i v-A*i u) := by linear_combination e
    have md := R.sub_mem mz (hi a)
    have mb := R.sub_mem (R.mul_mem md (hi v)) (R.mul_mem ma (hi u))
    have h := trace_expansion_compare f x y _ _ _ ox oy ((reg _).mp md)
      ((reg _).mp ma) ((reg _).mp mb) eq
    apply trace_expansion_point
    simpa [i] using h
  constructor
  · apply compare r u (-(s+i v+i V.a₁*r+i V.a₃)) mr
    · exact R.neg_mem (R.add_mem (R.add_mem (R.add_mem ms (hi v))
        (R.mul_mem (hi _) mr)) (hi _))
    · have h := c.2
      simp only [WeierstrassCurve.map] at h
      unfold i
      linear_combination h
  · apply compare s v (-(r^2+r*i u+(i u)^2+i V.a₂*(r+i u)+i V.a₄-i V.a₁*i v)) ms
    · exact R.neg_mem (R.sub_mem (R.add_mem (R.add_mem (R.add_mem (R.add_mem
        (R.pow_mem mr 2) (R.mul_mem mr (hi u))) (R.pow_mem (hi u) 2))
        (R.mul_mem (hi _) (R.add_mem mr (hi u)))) (hi _)) (R.mul_mem (hi _) (hi _)))
    · rw [cs]
      simp only [WeierstrassCurve.map]
      ring

end Q484.Crystal

