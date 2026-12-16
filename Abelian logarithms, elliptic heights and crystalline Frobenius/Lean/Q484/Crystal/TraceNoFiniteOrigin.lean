import Q484.Crystal.TraceFunctionGerm
import Q484.Crystal.Chord

namespace Q484.Crystal
open HahnSeries

theorem trace_no_finite_origin {L U : Type*} [Field L] [Field U] [Algebra L U]
    (V : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L) (x y : U)
    (a b : L) (r s : U)
    (ox : 0 ≤ (f x).order) (oy : 0 ≤ (f y).order)
    (or' : 0 ≤ (f r).order) (os : 0 ≤ (f s).order)
    (hx : (f x).coeff 0 ≠ a) (hr : (f r).coeff 0 = a) (hs : (f s).coeff 0 = b)
    (chord : chordEquations (V.map (algebraMap L U)) x y
      (algebraMap L U a) (algebraMap L U b) r s) :
    2*b + V.a₁*a + V.a₃ = 0 := by
  let i := algebraMap L U
  have he : s*x - i a*s + i V.a₁*(r*x) - i (V.a₁*a)*r +
      i V.a₃*x - i (V.a₃*a) - i a*y + y*r + i b*x - i b*r = 0 := by
    have h := chord.2
    simp only [WeierstrassCurve.map] at h
    unfold i
    rw [map_mul,map_mul]
    linear_combination h
  have scalar (c : L) (w : LaurentSeries L) :
      (algebraMap L (LaurentSeries L) c * w).coeff 0 = c * w.coeff 0 := by
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,coeff_single_mul,sub_zero]
  have const (c : L) : (algebraMap L (LaurentSeries L) c).coeff 0 = c := by
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,coeff_single_same]
  have h := congrArg (fun z : U => (f z).coeff 0) he
  simp only [i,map_add f,map_sub f,map_mul f,map_zero f,f.commutes,coeff_add,coeff_sub,
    scalar,const,coeff_zero,trace_coeff_zero_mul _ _ os ox,trace_coeff_zero_mul _ _ or' ox,
    trace_coeff_zero_mul _ _ oy or',hr,hs] at h
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination h

end Q484.Crystal
