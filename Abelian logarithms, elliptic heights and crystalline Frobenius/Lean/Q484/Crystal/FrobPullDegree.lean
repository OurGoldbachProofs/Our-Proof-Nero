import Q484.Crystal.FrobPullback

namespace Q484.Crystal
open WeierstrassCurve Module

variable {k : Type*} [Field k]

theorem trace_pull_finrank_comp {M N U : Type*} [Field M] [Field N] [Field U]
    [Algebra k M] [Algebra k N] [Algebra k U]
    (g : M →ₐ[k] U) (q : N →ₐ[k] M) :
    (letI := q.toRingHom.toAlgebra; finrank N M) *
      (letI := g.toRingHom.toAlgebra; finrank M U) =
      (letI := (g.comp q).toRingHom.toAlgebra; finrank N U) := by
  letI := q.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := (g.comp q).toRingHom.toAlgebra
  haveI : IsScalarTower N M U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact finrank_mul_finrank N M U

variable (S : Affine k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP S.FunctionField p]

theorem relative_frob_pull_finrank :
    letI := (relativeFrobPull S p).toRingHom.toAlgebra
    finrank (S.map (frobeniusEquiv k p).toRingHom).FunctionField S.FunctionField = p := by
  letI := (relativeFrobPull S p).toRingHom.toAlgebra
  let F := frobenius S.FunctionField p
  let e : S.FunctionField ≃+* F.fieldRange := RingEquiv.ofBijective
    (show S.FunctionField →+* F.fieldRange from
      { toFun := fun x => ⟨F x,x,rfl⟩
        map_one' := Subtype.ext (map_one F)
        map_zero' := Subtype.ext (map_zero F)
        map_add' := fun x y => Subtype.ext (map_add F x y)
        map_mul' := fun x y => Subtype.ext (map_mul F x y) })
    ⟨fun _ _ h => F.injective (congrArg Subtype.val h),
      fun y => by obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  refine Eq.trans ?_ (frob_weierstrass_finrank S p)
  apply Algebra.finrank_eq_of_equiv_equiv
    ((curveFieldEquiv S (frobeniusEquiv k p)).symm.trans e) (RingEquiv.refl S.FunctionField)
  rfl

theorem relative_frob_factor_finrank
    (π : S.FunctionField →ₐ[k] (S.map (frobeniusEquiv k p).toRingHom).FunctionField)
    (f : S.FunctionField →ₐ[k] S.FunctionField)
    (e : (relativeFrobPull S p).comp π = f)
    (h : letI := f.toRingHom.toAlgebra
         letI := Algebra.toModule (R := S.FunctionField) (A := S.FunctionField)
         finrank S.FunctionField S.FunctionField = p^2) :
    letI := π.toRingHom.toAlgebra
    finrank S.FunctionField (S.map (frobeniusEquiv k p).toRingHom).FunctionField = p := by
  subst f
  have t := trace_pull_finrank_comp (relativeFrobPull S p) π
  apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
  letI := π.toRingHom.toAlgebra
  exact (congrArg (fun n => finrank S.FunctionField
      (S.map (frobeniusEquiv k p).toRingHom).FunctionField * n)
    (relative_frob_pull_finrank S p).symm).trans (t.trans (h.trans (pow_two p)))

end Q484.Crystal
