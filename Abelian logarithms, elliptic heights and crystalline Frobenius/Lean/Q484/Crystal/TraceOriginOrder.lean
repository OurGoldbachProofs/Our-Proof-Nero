import Q484.Crystal.TraceTranscendental

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem origin_add_left {a b : LaurentSeries L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.order < b.order) : (a + b).order = a.order := by
  have ht : a.orderTop < b.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hb]
    exact WithTop.coe_lt_coe.mpr h
  have e := HahnSeries.orderTop_add_eq_left ht
  have hn : a + b ≠ 0 := HahnSeries.orderTop_ne_top.mp (e.trans_ne ht.ne_top)
  apply WithTop.coe_injective
  rw [HahnSeries.order_eq_orderTop_of_ne_zero hn, HahnSeries.order_eq_orderTop_of_ne_zero ha]
  exact e

open scoped Classical in
private theorem origin_pair_order (f : U →ₐ[L] LaurentSeries L) (u v : U)
    (fx : (f u).order = -2) (fy : (f v).order = -3) (p q : L[X]) :
    (f (aeval u p + aeval u q * v)).order =
      if q = 0 then -2 * (p.natDegree : ℤ)
      else if p = 0 then -2 * (q.natDegree : ℤ) - 3
      else min (-2 * (p.natDegree : ℤ)) (-2 * (q.natDegree : ℤ) - 3) := by
  classical
  have nz (r : L[X]) (hr : r ≠ 0) : f (aeval u r) ≠ 0 := by
    intro hz
    exact trace_transcendental f u fx ⟨r,hr,f.injective (hz.trans (map_zero f).symm)⟩
  by_cases hq : q = 0
  · rw [if_pos hq, hq, map_zero, zero_mul, add_zero]
    by_cases hp : p = 0
    · simp [hp]
    exact trace_polynomial_order f u fx p hp
  rw [if_neg hq, map_add, map_mul]
  have nv : f v ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at fy; omega
  have nq := mul_ne_zero (nz q hq) nv
  have oq : (f (aeval u q) * f v).order = -2 * (q.natDegree : ℤ) - 3 := by
    rw [HahnSeries.order_mul (nz q hq) nv, trace_polynomial_order f u fx q hq, fy]
    ring
  by_cases hp : p = 0
  · rw [if_pos hp,hp,map_zero,map_zero,zero_add,oq]
  rw [if_neg hp]
  have op := trace_polynomial_order f u fx p hp
  rcases lt_or_gt_of_ne (show (f (aeval u p)).order ≠ (f (aeval u q)*f v).order by omega) with h|h
  · rw [origin_add_left (nz p hp) nq h, op, min_eq_left (by omega)]
  · rw [add_comm, origin_add_left nq (nz p hp) h, oq, min_eq_right (by omega)]

theorem trace_origin_order (V : WeierstrassCurve.Affine L)
    (f g : V.FunctionField →ₐ[L] LaurentSeries L)
    (fx : (f (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X))).order = -2)
    (fy : (f (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial))).order = -3)
    (gx : (g (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X))).order = -2)
    (gy : (g (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial))).order = -3)
    (z : V.FunctionField) : (f z).order = (g z).order := by
  let i := IsScalarTower.toAlgHom L V.CoordinateRing V.FunctionField
  let u := i (AdjoinRoot.of V.polynomial X)
  let v := i (AdjoinRoot.root V.polynomial)
  have eq : i.comp (AdjoinRoot.ofAlgHom L V.polynomial) = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have ep (p : L[X]) : i (algebraMap L[X] V.CoordinateRing p) = aeval u p :=
    DFunLike.congr_fun eq p
  have h (a : V.CoordinateRing) : (f (i a)).order = (g (i a)).order := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
    rw [Algebra.smul_def,Algebra.smul_def,map_add i,map_mul i,map_mul i,map_one i,mul_one,ep,ep]
    exact (origin_pair_order f u v fx fy p q).trans (origin_pair_order g u v gx gy p q).symm
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective V.CoordinateRing z
  have nb : i b ≠ 0 := by
    intro e
    exact nonZeroDivisors.ne_zero hb ((IsFractionRing.injective V.CoordinateRing V.FunctionField)
      (show i b = i 0 from e.trans (map_zero i).symm))
  have he' : i a = z * i b := (div_eq_iff nb).mp he
  have ha := h a
  have hb' := h b
  rw [he',map_mul,map_mul,HahnSeries.order_mul (show f z ≠ 0 from fun e => hz (f.injective (e.trans (map_zero f).symm)))
    (show f (i b) ≠ 0 from fun e => nb (f.injective (e.trans (map_zero f).symm))),
    HahnSeries.order_mul (show g z ≠ 0 from fun e => hz (g.injective (e.trans (map_zero g).symm)))
    (show g (i b) ≠ 0 from fun e => nb (g.injective (e.trans (map_zero g).symm))),hb'] at ha
  exact add_right_cancel ha

end Q484.Crystal


