import Q484.Crystal.PlaneSpecialize

namespace Q484.Crystal
open MvPolynomial

/-- A cross-multiplied identity of two rational coordinates survives at
every specialization on the common domain of both formulas. -/
theorem specialize_graph_identity {B k : Type*} [CommRing B] [Field k]
    (s : B →+* k) (E : WeierstrassCurve B)
    (a b c d : MvPolynomial Bool B) (h : planeEquation E ∣ a*d - b*c)
    (z : Bool → k) (hz : (E.map s).toAffine.Equation (z false) (z true))
    (hb : eval z (MvPolynomial.map s b) ≠ 0)
    (hd : eval z (MvPolynomial.map s d) ≠ 0) :
    eval z (MvPolynomial.map s a) / eval z (MvPolynomial.map s b) =
    eval z (MvPolynomial.map s c) / eval z (MvPolynomial.map s d) := by
  rw [WeierstrassCurve.Affine.equation_iff] at hz
  have he : eval z (planeEquation (E.map s)) = 0 := by
    simp only [planeEquation, planeCleared, map_sub, map_add, map_mul, map_pow,
      eval_C, eval_X, one_pow, mul_one]
    exact sub_eq_zero.mpr hz
  obtain ⟨q,hq⟩ := h
  have hm := congrArg ((eval z).comp (MvPolynomial.map s)) hq
  simp only [RingHom.comp_apply,map_sub,map_mul,planeEquation_map,he,zero_mul] at hm
  rw [div_eq_div_iff hb hd,mul_comm (eval z (MvPolynomial.map s c))]
  exact sub_eq_zero.mp hm

end Q484.Crystal
