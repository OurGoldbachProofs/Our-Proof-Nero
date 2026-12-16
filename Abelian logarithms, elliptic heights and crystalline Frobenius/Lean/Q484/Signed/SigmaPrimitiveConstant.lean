import Q484.Signed.SigmaRegularCurve

namespace Q484.Signed
open HahnSeries Polynomial Q484.Crystal
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem sigma_cancel_pole (x y : LaurentSeries L)
    (hx : x.order < -1) (hy : x.order < y.order) (h : -1 ≤ (x+y).order) : False := by
  have he : (x+y).coeff x.order = 0 := coeff_eq_zero_of_lt_order (lt_of_lt_of_le hx h)
  rw [HahnSeries.coeff_add,coeff_eq_zero_of_lt_order hy,add_zero,coeff_order_eq_zero] at he
  rw [he,order_zero] at hx
  omega

theorem sigma_even_odd (f : U →ₐ[L] LaurentSeries L) (u v : U)
    (ov : (f v).order = -3)
    (deg : ∀ A : L[X], A ≠ 0 → (f (aeval u A)).order = -2 * (A.natDegree : ℤ))
    (A B : L[X]) (h : -1 ≤ (f (aeval u A + aeval u B * v)).order) :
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
  · exact sigma_cancel_pole _ _ (by omega) hlt h
  rw [add_comm] at h
  exact sigma_cancel_pole _ _ (by omega) (by omega) h

variable [CharZero L]

private theorem sigma_primitive_bound (f : U →ₐ[L] LaurentSeries L)
    (δ : Derivation L U U)
    (hd : ∀ (z : U) (j : ℤ), (f (δ z)).coeff (j-1) = (j : L) * (f z).coeff j)
    (u z : U) (a b : L) (hz : δ z = algebraMap L U a + b • u)
    (k : ℤ) (hk : k ≤ 0) (hu : k - 1 ≤ (f u).order) : k ≤ (f z).order := by
  by_contra! h
  let j := (f z).order
  have hj : j < k := h
  have he := hd z j
  rw [hz, Algebra.smul_def, map_add, map_mul, f.commutes, f.commutes, HahnSeries.coeff_add,
    LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.C_apply, coeff_single_of_ne (show j - 1 ≠ 0 by omega),
    zero_add, HahnSeries.coeff_single_zero_mul,
    coeff_eq_zero_of_lt_order (show j - 1 < (f u).order by omega), mul_zero] at he
  have hj' : (j : L) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hz' := (mul_eq_zero.mp he.symm).resolve_left hj'
  rw [coeff_order_eq_zero.mp hz', order_zero] at h
  omega

theorem sigma_primitive_constant {P : Type*} [Zero P] (E : WeierstrassCurve L)
    (F : P → U →ₐ[L] LaurentSeries L) (u v : U)
    (ou : (F 0 u).order = -2) (ov : (F 0 v).order = -3)
    (src : v^2 + algebraMap L U E.a₁*u*v + algebraMap L U E.a₃*v =
      u^3 + algebraMap L U E.a₂*u^2 + algebraMap L U E.a₄*u + algebraMap L U E.a₆)
    (affine : traceAffineValuations F (Algebra.adjoin L ({u,v} : Set U)))
    (δ : Derivation L U U)
    (hd : ∀ q (z : U) (j : ℤ), (F q (δ z)).coeff (j-1) = (j : L) * (F q z).coeff j)
    (z : U) (a b : L) (hz : δ z = algebraMap L U a + b • u) :
    ∃ c : L, z = algebraMap L U c := by
  have h := sigma_primitive_bound (F 0) δ (hd 0) u z a b hz (-1) (by decide) (by omega)
  have hr : z ∈ Algebra.adjoin L ({u,v} : Set U) := by
    apply traceGlobalRing
    intro m hm
    obtain ⟨q,res,reg,val⟩ := affine m hm
    have hu : 0 ≤ (F q u).order := reg ⟨u,Algebra.subset_adjoin (by simp)⟩
    exact trace_local_denominator _ m (F q) res reg val z
      (sigma_primitive_bound (F q) δ (hd q) u z a b hz 0 le_rfl (by omega))
  obtain ⟨A,B,rfl⟩ := trace_affine_ring E u v src z hr
  exact sigma_even_odd (F 0) u v ov (trace_polynomial_order (F 0) u ou) A B h

end Q484.Signed
