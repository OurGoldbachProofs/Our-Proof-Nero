import Mathlib

namespace Q484.Crystal
open TrivSqZeroExt DualNumber

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra (DualNumber R) S]
    [Module.Free (DualNumber R) S]

theorem trace_transport_dual_split (p : ℕ) (u : S)
    (hu : (p : S) * u ∈ Ideal.span {algebraMap (DualNumber R) S ε}) :
    ∃ u₀ u₁ : S, u = u₀ + algebraMap (DualNumber R) S ε * u₁ ∧ (p : S) * u₀ = 0 := by
  classical
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hu
  have hp : (p : DualNumber R) • u = (ε : DualNumber R) • v := by
    rw [Algebra.smul_def,Algebra.smul_def,map_natCast]
    exact hv
  let b := Module.Free.chooseBasis (DualNumber R) S
  let c : DualNumber R → DualNumber R := fun x => inl x.fst
  let d : DualNumber R → DualNumber R := fun x => inl x.snd
  have hc : c 0 = 0 := by simp [c]
  have hd : d 0 = 0 := by simp [d]
  refine ⟨b.repr.symm ((b.repr u).mapRange c hc),b.repr.symm ((b.repr u).mapRange d hd),?_,?_⟩
  · rw [← Algebra.smul_def]
    apply b.repr.injective
    rw [map_add,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    apply Finsupp.ext
    intro i
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul,c,d]
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]
  · rw [← map_natCast (algebraMap (DualNumber R) S) p,← Algebra.smul_def]
    apply b.repr.injective
    rw [map_smul,LinearEquiv.apply_symm_apply,map_zero]
    apply Finsupp.ext
    intro i
    have e := DFunLike.congr_fun (congrArg b.repr hp) i
    rw [map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at e
    have hz : (p : R) * (b.repr u i).fst = 0 := by
      simpa only [fst_mul,fst_natCast,fst_eps,zero_mul] using congrArg TrivSqZeroExt.fst e
    simp only [Finsupp.smul_apply,Finsupp.mapRange_apply,Finsupp.zero_apply,smul_eq_mul,c]
    rw [← inl_natCast,← inl_mul,hz,inl_zero]

theorem trace_transport_dual_rep (p : ℕ) :
    ∀ x ∈ Ideal.span {(p : S)}, x ∈ Ideal.span {algebraMap (DualNumber R) S ε} →
      ∃ y ∈ Ideal.span {(p : S)}, x = algebraMap (DualNumber R) S ε * y := by
  intro x hx h
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨u₀,u₁,e,h₀⟩ := trace_transport_dual_split R S p u h
  refine ⟨(p : S) * u₁,Ideal.mem_span_singleton.mpr ⟨u₁,rfl⟩,?_⟩
  rw [e,mul_add,h₀,zero_add,mul_left_comm]

end Q484.Crystal
