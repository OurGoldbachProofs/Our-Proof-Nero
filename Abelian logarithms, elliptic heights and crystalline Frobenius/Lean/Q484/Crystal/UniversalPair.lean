import Q484.Crystal.UniversalSpread
namespace Q484.Crystal
open Polynomial

/-- A universally quantified implication between polynomial equations
on the geometric generic fibre persists at all parameter values outside
a finite set, after choosing a point of the coefficient model. -/
theorem spread_pair (k : Type*) [Field k] [IsAlgClosed k]
    {σ I J τ M N S L : Type*} [Finite τ] [Fintype M] [Fintype N] [Finite σ] [Fintype I] [Fintype J]
    [CommRing S] [Algebra k[X] S] [Algebra.FiniteType k[X] S]
    [Field L] [IsAlgClosed L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L]
    (g : S →ₐ[k[X]] L) (P : I → MvPolynomial σ S) (D : MvPolynomial σ S)
    (H : J → MvPolynomial σ S) (law : validOn g.toRingHom P D H)
    (T : M → MvPolynomial τ S) (R : MvPolynomial τ S)
    (A : N → MvPolynomial τ S) (other : validOn g.toRingHom T R A) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ s : S →+* k, (∀ p : k[X], s (algebraMap k[X] S p) = p.eval j) ∧
        validOn s P D H ∧ validOn s T R A := by
  classical
  obtain ⟨n,_,a,ha⟩ := generic_certificate g.toRingHom P D H law
  obtain ⟨m,c,hc⟩ := model_generators (k := k) (B := S)
  obtain ⟨B,hB,inc,U,hU⟩ := witness_model k (Finset.univ.image (g ∘ c))
    (fun u : J × I => a u.1 u.2)
  obtain ⟨φ,hφ⟩ := model_factor g B c hc (fun i => inc _ (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ i,rfl⟩))
  have ho : validOn B.val.toRingHom (MvPolynomial.map φ.toRingHom ∘ T)
      (MvPolynomial.map φ.toRingHom R) (MvPolynomial.map φ.toRingHom ∘ A) := by
    unfold validOn at other ⊢
    simpa only [Function.comp_apply,MvPolynomial.map_map,
      show B.val.toRingHom.comp φ.toRingHom = g.toRingHom from congrArg AlgHom.toRingHom hφ]
      using other
  obtain ⟨f,hf,hs⟩ := spread_universal_law k B.val _ _ _ ho
  refine ⟨f,hf,fun j hj => ?_⟩
  obtain ⟨s,hs,ht⟩ := hs j hj
  refine ⟨s.comp φ.toRingHom,fun p => ?_,?_,?_⟩
  · change s (φ (algebraMap k[X] S p)) = _
    rw [φ.commutes,hs]
  · refine specialize_certificate g.toRingHom φ.toRingHom B.val.toRingHom
      Subtype.val_injective (congrArg AlgHom.toRingHom hφ) s P D H n
      (fun j i => U (j,i)) ?_
    intro l
    rw [ha]
    apply Finset.sum_congr rfl
    intro i _
    rw [hU]

  · unfold validOn at ht ⊢
    simpa only [Function.comp_apply,MvPolynomial.map_map] using ht

end Q484.Crystal



