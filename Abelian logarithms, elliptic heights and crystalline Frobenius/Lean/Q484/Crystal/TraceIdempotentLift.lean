import Mathlib

namespace Q484.Crystal
open IsLocalRing Polynomial
variable {R : Type*} [CommRing R]

private theorem trace_idempotent_unit (x : R) (h : IsIdempotentElem x) :
    IsUnit (x+x-1) := by

  have e : (x+x-1)*(x+x-1) = 1 := by
    change x*x = x at h
    linear_combination 4*h
  exact isUnit_of_mul_isUnit_left (show IsUnit ((x+x-1)*(x+x-1)) by rw [e]; exact isUnit_one)

theorem trace_idempotent_unique_jac (I : Ideal R) (hj : I ≤ Ring.jacobson R)
    {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : a = b := by
  letI := isLocalHom_of_le_jacobson hj
  have hu : IsUnit (a+b-1) := by
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    rw [map_sub,map_add,map_one,h]
    exact trace_idempotent_unit _ (hb.map (Ideal.Quotient.mk I))
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  rw [zero_mul]
  change a*a = a at ha
  change b*b = b at hb
  linear_combination ha - hb

theorem trace_idempotent_unique (I : Ideal R) [IsAdicComplete I R]
    {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : a = b :=
  trace_idempotent_unique_jac I (IsAdicComplete.le_jacobson I) ha hb h

theorem trace_idempotent_unique_finite (B : Type*) [CommRing B] [IsLocalRing B]
    [Algebra B R] [Module.Finite B R] {a b : R} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b)
    (h : Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B R)) a =
      Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B R)) b) : a = b := by
  refine trace_idempotent_unique_jac _ ?_ ha hb h
  rw [Ring.jacobson_eq_sInf_isMaximal]
  apply le_sInf
  intro J hJ
  haveI : J.IsMaximal := hJ
  apply Ideal.map_le_iff_le_comap.mpr
  exact (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal
    (R := B) J)).ge

theorem trace_idempotent_lift (I : Ideal R) [IsAdicComplete I R]
    (e : R ⧸ I) (he : IsIdempotentElem e) :
    ∃! a : R, IsIdempotentElem a ∧ Ideal.Quotient.mk I a = e := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective e
  let f : R[X] := X^2-X
  have hm : f.Monic := by
    unfold f
    apply monic_X_pow_sub
    compute_degree!
  have hx : f.eval x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [f,eval_sub,eval_mul,eval_X,map_sub,map_mul,pow_two,he.eq,sub_self]
  have hd : IsUnit (Ideal.Quotient.mk I (f.derivative.eval x)) := by
    simpa [f,pow_two,derivative_mul,two_mul] using trace_idempotent_unit _ he
  obtain ⟨a,ha,hax⟩ := HenselianRing.is_henselian (I := I) f hm x hx hd
  have hia : IsIdempotentElem a := by
    simpa [IsRoot,f,pow_two,sub_eq_zero,IsIdempotentElem] using ha
  have eq := Ideal.Quotient.eq.mpr hax
  exact ⟨a,⟨hia,eq⟩,fun b hb => trace_idempotent_unique I hb.1 hia (hb.2.trans eq.symm)⟩



set_option maxHeartbeats 800000 in
open AdicCompletion in
private theorem trace_complete_fin {B : Type*} [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] (n : ℕ) : IsAdicComplete I (Fin n → B) := by
  apply of_bijective_iff.mp
  have h (v : Fin n → B) (i : Fin n) :
      piEquivFin I n (of I _ v) i = of I B (v i) := by
    simp only [piEquivFin_apply, AdicCompletion.pi, LinearMap.pi_apply,
      AdicCompletion.map_of, LinearMap.proj_apply]
  constructor
  · intro x y e
    funext i
    apply of_injective I B
    rw [← h, ← h, e]
  · intro y
    choose x hx using fun i => of_surjective I B (piEquivFin I n y i)
    refine ⟨x,(piEquivFin I n).injective ?_⟩
    funext i
    exact (h x i).trans (hx i)

open AdicCompletion in
private theorem trace_precomplete_finite (B : Type*) [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] [Algebra B R] [Module.Finite B R] : IsPrecomplete I R := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' B R
  haveI := trace_complete_fin I n
  apply of_surjective_iff.mp
  intro y
  obtain ⟨v,rfl⟩ := map_surjective_of_mkQ_comp_surjective (I := I) (f := f)
    ((Submodule.mkQ_surjective _).comp hf) y
  obtain ⟨x,rfl⟩ := of_surjective I _ v
  exact ⟨f x,(map_of I f x).symm⟩

theorem trace_idempotent_lift_finite (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra B R] [Module.Finite B R]
    [IsHausdorff (maximalIdeal B) R]
    (e : R ⧸ (maximalIdeal B).map (algebraMap B R)) (he : IsIdempotentElem e) :
    ∃! a : R, IsIdempotentElem a ∧
      Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B R)) a = e := by
  haveI := trace_precomplete_finite (R := R) B (maximalIdeal B)
  haveI : IsAdicComplete (maximalIdeal B) R := { }
  haveI : IsAdicComplete ((maximalIdeal B).map (algebraMap B R)) R :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr inferInstance
  exact trace_idempotent_lift _ e he



open AdicCompletion in
theorem trace_idempotent_lift_free (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra B R] [Module.Finite B R]
    [Module.Free B R]
    (e : R ⧸ (maximalIdeal B).map (algebraMap B R)) (he : IsIdempotentElem e) :
    ∃! a : R, IsIdempotentElem a ∧
      Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B R)) a = e := by
  let v := (Module.finBasis B R).equivFun
  haveI := trace_complete_fin (maximalIdeal B) (Module.finrank B R)
  haveI : IsHausdorff (maximalIdeal B) R := by
    apply of_injective_iff.mp
    intro x y h
    apply v.injective
    apply of_injective (maximalIdeal B) (Fin (Module.finrank B R) → B)
    have t := congrArg (AdicCompletion.map (maximalIdeal B) v.toLinearMap) h
    rw [map_of,map_of] at t
    exact t
  exact trace_idempotent_lift_finite B e he

end Q484.Crystal


