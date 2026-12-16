import Q484.Crystal.TraceFunctionGerm
import Q484.Crystal.Chord

namespace Q484.Signed
open HahnSeries Q484.Crystal

theorem sigma_chord_pole {K : Type*} [Field K] [CharZero K]
    (V : WeierstrassCurve K) (h1 : V.a₁ = 0) (h3 : V.a₃ = 0)
    (x y r s : LaurentSeries K) (i j : K) (hj : j ≠ 0)
    (ox : 0 ≤ x.order) (oy : 0 ≤ y.order)
    (hr : traceExpansion r i) (hs : traceExpansion s j)
    (h : chordEquations (V.map (algebraMap K (LaurentSeries K))).toAffine x y
      (algebraMap K (LaurentSeries K) i) (algebraMap K (LaurentSeries K) j) r s) :
    x.coeff 0 = i := by
  have co (z : LaurentSeries K) (a : K) (hz : traceExpansion z a) : z.coeff 0 = a := by
    obtain ⟨w,hw,hc⟩ := hz
    rw [← hw]
    change (w : LaurentSeries K).coeff 0 = a
    simpa [PowerSeries.coeff_coe] using hc
  have sub (a b : LaurentSeries K) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ (a-b).order := by
    rw [trace_order_regular]
    intro n hn
    rw [coeff_sub, (trace_order_regular _).mp ha n hn,
      (trace_order_regular _).mp hb n hn, sub_self]
  have sc (a : K) : 0 ≤ (algebraMap K (LaurentSeries K) a).order := by
    rw [trace_order_regular]
    intro n hn
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact coeff_single_of_ne (by omega)
  have os : 0 ≤ (s+y).order := by
    rw [trace_order_regular]
    intro n hn
    rw [coeff_add, (trace_order_regular _).mp (trace_expansion_regular _ _ hs) n hn,
      (trace_order_regular _).mp oy n hn, add_zero]
  have e := h.2
  simp only [WeierstrassCurve.map,h1,h3,map_zero,zero_mul,add_zero] at e
  have d := congrArg (fun z : LaurentSeries K => z.coeff 0) e
  rw [trace_coeff_zero_mul _ _ os (sub _ _ ox (sc i)),
    trace_coeff_zero_mul _ _ (sub _ _ oy (sc j)) (sub _ _ ox (trace_expansion_regular _ _ hr)),
    coeff_add, coeff_sub, coeff_sub, coeff_sub, co r i hr, co s j hs,
    LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.C_apply, coeff_single_same, coeff_single_same] at d
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (2*j) * (x.coeff 0 - i) = 0 by linear_combination d)).resolve_left
  exact mul_ne_zero two_ne_zero hj

end Q484.Signed
