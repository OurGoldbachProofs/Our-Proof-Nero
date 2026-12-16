import Mathlib

namespace Q484.Crystal

theorem trace_idempotent_branch_free (B : Type*) [CommRing B] [IsLocalRing B]
    {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (e : R) (he : IsIdempotentElem e) :
    Module.Finite B (R ⧸ Ideal.span ({e} : Set R)) ∧
      Module.Free B (R ⧸ Ideal.span ({e} : Set R)) := by
  let I := Ideal.span ({e} : Set R)
  let q := Ideal.Quotient.mkₐ B I
  haveI : Module.Finite B (R ⧸ I) :=
    Module.Finite.of_surjective q.toLinearMap (fun y => Ideal.Quotient.mk_surjective y)
  let m : R →ₗ[R] R := LinearMap.mul R R (1-e)
  have hker : I ≤ LinearMap.ker m := by
    unfold I
    rw [Ideal.span_singleton_le_iff_mem]
    change (1-e)*e = 0
    rw [sub_mul,one_mul,he.eq,sub_self]
  let s := (I.liftQ m hker).restrictScalars B
  have hs : q.toLinearMap.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I ((1-e)*x) = Ideal.Quotient.mk I x
    have hz : Ideal.Quotient.mk I e = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton e))
    rw [map_mul,map_sub,map_one,hz,sub_zero,one_mul]
  haveI : Module.Projective B (R ⧸ I) := Module.Projective.of_split _ _ hs
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

theorem trace_idempotent_one_branch_free (B : Type*) [CommRing B] [IsLocalRing B]
    {R : Type*} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (e : R) (he : IsIdempotentElem e) :
    Module.Finite B (R ⧸ Ideal.span ({1-e} : Set R)) ∧
      Module.Free B (R ⧸ Ideal.span ({1-e} : Set R)) := by
  apply trace_idempotent_branch_free B (1-e)
  change (1-e)*(1-e) = 1-e
  change e*e = e at he
  linear_combination he

noncomputable def traceIdempotentBranchPoints (B : Type*) [CommRing B]
    {R : Type*} [CommRing R] [Algebra B R] (e : R)
    (S : Type*) [CommRing S] [Algebra B S] :
    ((R ⧸ Ideal.span ({1-e} : Set R)) →ₐ[B] S) ≃ {x : R →ₐ[B] S // x e = 1} where
  toFun x := ⟨x.comp (Ideal.Quotient.mkₐ B _), by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr
      (show 1-e ∈ Ideal.span ({1-e} : Set R) from Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_one,sub_eq_zero] at h
    change x (Ideal.Quotient.mk _ e) = 1
    rw [← h,map_one]⟩
  invFun x := Ideal.Quotient.liftₐ _ x.val (by
    have h : Ideal.span ({1-e} : Set R) ≤ RingHom.ker x.val.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
      change x.val (1-e) = 0
      rw [map_sub,map_one,x.property,sub_self]
    exact fun a ha => h ha)
  left_inv x := by
    apply AlgHom.ext
    intro a
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  right_inv x := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    rfl

end Q484.Crystal

