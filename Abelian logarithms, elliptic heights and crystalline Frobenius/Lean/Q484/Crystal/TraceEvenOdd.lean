import Mathlib

namespace Q484.Crystal
open HahnSeries Polynomial
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem trace_cancel_negative (x y : LaurentSeries L)
    (hx : x.order < 0) (hy : x.order < y.order) (h : 0 ≤ (x+y).order) : False := by
  have he : (x+y).coeff x.order = 0 := coeff_eq_zero_of_lt_order (lt_of_lt_of_le hx h)
  rw [HahnSeries.coeff_add,coeff_eq_zero_of_lt_order hy,add_zero,coeff_order_eq_zero] at he
  rw [he,order_zero] at hx
  exact (lt_irrefl _) hx

theorem trace_even_odd (f : U →ₐ[L] LaurentSeries L) (u v : U)
    (ov : (f v).order = -3)
    (deg : ∀ A : L[X], A ≠ 0 → (f (aeval u A)).order = -2 * (A.natDegree : ℤ))
    (A B : L[X]) (h : 0 ≤ (f (aeval u A + aeval u B * v)).order) :
    ∃ b : L, aeval u A + aeval u B * v = algebraMap L U b := by
  by_cases hb : B = 0
  · rw [hb,map_zero,zero_mul,add_zero] at h ⊢
    by_cases ha : A = 0
    · exact ⟨0,by rw [ha,map_zero,map_zero]⟩
    rw [deg A ha] at h
    have e : A.natDegree = 0 := by omega
    refine ⟨A.coeff 0, ?_⟩
    exact (congrArg (aeval u) (eq_C_of_natDegree_eq_zero e)).trans (aeval_C _ _)
  have nv : f v ≠ 0 := by intro e; rw [e,order_zero] at ov; omega
  have nb : f (aeval u B) ≠ 0 := by
    intro e
    have e' := deg B hb
    rw [e,order_zero] at e'
    have nd : B.natDegree = 0 := by omega
    have nz : B.coeff 0 ≠ 0 := by
      intro hz
      exact hb ((eq_C_of_natDegree_eq_zero nd).trans (by rw [hz,map_zero]))
    have eq := congrArg (fun P : L[X] => f (aeval u P)) (eq_C_of_natDegree_eq_zero nd)
    simp only [aeval_C,f.commutes,e] at eq
    exact nz ((algebraMap L (LaurentSeries L)).injective (eq.symm.trans (map_zero _).symm))
  rw [map_add,map_mul] at h
  have od := order_mul nb nv
  rw [deg B hb,ov] at od
  by_cases ha : A = 0
  · rw [ha,map_zero,map_zero,zero_add] at h
    omega
  have oa := deg A ha
  exfalso
  by_cases hlt : (f (aeval u A)).order < (f (aeval u B) * f v).order
  · exact trace_cancel_negative _ _ (by omega) hlt h
  rw [add_comm] at h
  exact trace_cancel_negative _ _ (by omega) (by omega) h

end Q484.Crystal


