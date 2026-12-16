import Q484.Crystal.TraceTranscendental

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem scaled_add_left {a b : LaurentSeries L} (ha : a ≠ 0) (hb : b ≠ 0)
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

theorem trace_scaled_polynomial_order (m : ℤ) (hm : 0 < m) (f : U →ₐ[L] LaurentSeries L) (u : U)
    (ou : (f u).order = -2 * m) (A : L[X]) (ha : A ≠ 0) :
    (f (aeval u A)).order = m * (-2 * (A.natDegree : ℤ)) := by
  have nu : f u ≠ 0 := by
    intro e
    rw [e, HahnSeries.order_zero] at ou
    omega
  have op (n : ℕ) : (f u ^ n).order = m * (-2 * (n : ℤ)) := by
    rw [HahnSeries.order_pow, ou, nsmul_eq_mul]
    ring
  have hc (i : ℤ) (hi : i ≤ m * (-2 * (A.natDegree : ℤ))) :
      (f (aeval u A)).coeff i = A.coeff A.natDegree * (f u ^ A.natDegree).coeff i := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum, HahnSeries.coeff_sum, Finset.sum_eq_single A.natDegree]
    · rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, f.commutes, map_pow,
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    · intro n hn hne
      rw [Finset.mem_range] at hn
      rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, f.commutes, map_pow,
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
        HahnSeries.coeff_eq_zero_of_lt_order (x := f u ^ n) (i := i) (by rw [op]; exact hi.trans_lt (mul_lt_mul_of_pos_left (by omega) hm)),
        mul_zero]
    · simp
  have nc : (f u ^ A.natDegree).coeff (m * (-2 * (A.natDegree : ℤ))) ≠ 0 := by
    rw [← op]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (pow_ne_zero _ nu)
  have na : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr ha
  have nz := (hc _ le_rfl).trans_ne (mul_ne_zero na nc)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero nz)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero nz)).mpr ?_)
  intro i hi
  rw [hc i hi.le, HahnSeries.coeff_eq_zero_of_lt_order (x := f u ^ A.natDegree)
    (i := i) (by rw [op]; exact hi), mul_zero]

private theorem scaled_pair_order (f g : U →ₐ[L] LaurentSeries L) (u v : U)
    (n : ℤ) (hn : 0 < n) (fx : (f u).order = -2*n) (fy : (f v).order = -3*n)
    (gx : (g u).order = -2) (gy : (g v).order = -3) (p q : L[X]) :
    (f (aeval u p + aeval u q * v)).order =
      n * (g (aeval u p + aeval u q * v)).order := by
  have nz (e : U →ₐ[L] LaurentSeries L) (r : L[X]) (hr : r ≠ 0) : e (aeval u r) ≠ 0 := by
    intro hz
    exact trace_transcendental g u gx ⟨r,hr,e.injective (hz.trans (map_zero e).symm)⟩
  by_cases hq : q = 0
  · rw [hq,map_zero,zero_mul,add_zero]
    by_cases hp : p = 0
    · simp [hp]
    rw [trace_scaled_polynomial_order n hn f u fx p hp,trace_polynomial_order g u gx p hp]
  rw [map_add,map_add,map_mul,map_mul]
  have nf : f v ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at fy; omega
  have ng : g v ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at gy; omega
  have nqf := mul_ne_zero (nz f q hq) nf
  have nqg := mul_ne_zero (nz g q hq) ng
  have oq : (g (aeval u q)*g v).order = -2 * (q.natDegree : ℤ) - 3 := by
    rw [HahnSeries.order_mul (nz g q hq) ng,trace_polynomial_order g u gx q hq,gy]
    ring
  have eq : (f (aeval u q)*f v).order = n * (g (aeval u q)*g v).order := by
    rw [HahnSeries.order_mul (nz f q hq) nf,trace_scaled_polynomial_order n hn f u fx q hq,fy,oq]
    ring
  by_cases hp : p = 0
  · simpa [hp] using eq
  have op := trace_polynomial_order g u gx p hp
  have ep : (f (aeval u p)).order = n * (g (aeval u p)).order := by
    rw [trace_scaled_polynomial_order n hn f u fx p hp,op]
  rcases lt_or_gt_of_ne (show (g (aeval u p)).order ≠ (g (aeval u q)*g v).order by omega) with h|h
  · rw [scaled_add_left (nz g p hp) nqg h, scaled_add_left (nz f p hp) nqf
      (by rw [ep,eq]; exact mul_lt_mul_of_pos_left h hn),ep]
  · rw [add_comm (f _),add_comm (g _),scaled_add_left nqg (nz g p hp) h,
      scaled_add_left nqf (nz f p hp) (by rw [ep,eq]; exact mul_lt_mul_of_pos_left h hn),eq]

theorem trace_scaled_order (V : WeierstrassCurve.Affine L)
    (f g : V.FunctionField →ₐ[L] LaurentSeries L)
    (n : ℤ) (hn : 0 < n)
    (fx : (f (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X))).order = -2*n)
    (fy : (f (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial))).order = -3*n)
    (gx : (g (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X))).order = -2)
    (gy : (g (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial))).order = -3)
    (z : V.FunctionField) : (f z).order = n * (g z).order := by
  let i := IsScalarTower.toAlgHom L V.CoordinateRing V.FunctionField
  let u := i (AdjoinRoot.of V.polynomial X)
  let v := i (AdjoinRoot.root V.polynomial)
  have eq : i.comp (AdjoinRoot.ofAlgHom L V.polynomial) = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have ep (p : L[X]) : i (algebraMap L[X] V.CoordinateRing p) = aeval u p :=
    DFunLike.congr_fun eq p
  have h (a : V.CoordinateRing) : (f (i a)).order = n * (g (i a)).order := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
    rw [Algebra.smul_def,Algebra.smul_def,map_add i,map_mul i,map_mul i,map_one i,mul_one,ep,ep]
    exact scaled_pair_order f g u v n hn fx fy gx gy p q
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
    (show g (i b) ≠ 0 from fun e => nb (g.injective (e.trans (map_zero g).symm))),mul_add,hb'] at ha
  exact add_right_cancel ha

end Q484.Crystal
