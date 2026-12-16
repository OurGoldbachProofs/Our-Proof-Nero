import Mathlib

namespace Q484.Signed

private theorem kernel_cokernel_exact {S A V B : Type*} [CommRing S]
    [AddCommGroup A] [AddCommGroup V] [AddCommGroup B]
    [Module S A] [Module S V] [Module S B]
    (i : A →ₗ[S] V) (T : Module.End S V) (q : V →ₗ[S] B)
    (hi : Function.Injective i) (hiT : Function.Exact i T)
    (hTq : Function.Exact T q) (hq : Function.Surjective q)
    (h : Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype)) :
    Function.Bijective (q.comp i) := by
  have he (v w : V) : q v = q w ↔ (LinearMap.range T).mkQ v = (LinearMap.range T).mkQ w := by
    rw [← sub_eq_zero, ← map_sub, hTq, ← sub_eq_zero, ← map_sub]
    change v - w ∈ LinearMap.range T ↔ v - w ∈ LinearMap.ker (LinearMap.range T).mkQ
    rw [Submodule.ker_mkQ]
  constructor
  · intro x y hxy
    have hx : i x ∈ LinearMap.ker T := (hiT _).mpr ⟨x,rfl⟩
    have hy : i y ∈ LinearMap.ker T := (hiT _).mpr ⟨y,rfl⟩
    have hxye : (⟨i x,hx⟩ : LinearMap.ker T) = ⟨i y,hy⟩ := h.1 ((he _ _).mp hxy)
    exact hi (congrArg Subtype.val hxye)
  · intro b
    obtain ⟨v, rfl⟩ := hq b
    obtain ⟨w, hw⟩ := h.2 ((LinearMap.range T).mkQ v)
    obtain ⟨x, hx⟩ := (hiT w.val).mp w.property
    refine ⟨x, (he (i x) v).mpr ?_⟩
    rw [hx]
    exact hw

/-- Flat extension preserves the exact sequence with kernel and cokernel.
No finiteness assumption on the module is required. -/
theorem kernel_cokernel_baseChange {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Module.Flat R S] {M : Type*} [AddCommGroup M] [Module R M]
    (E : Module.End R M)
    (h : Function.Bijective ((LinearMap.range (E.baseChange S)).mkQ.comp
      (LinearMap.ker (E.baseChange S)).subtype)) :
    Function.Bijective (((LinearMap.range E).mkQ.comp (LinearMap.ker E).subtype).baseChange S) := by
  have hi : Function.Exact (LinearMap.ker E).subtype E := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hq : Function.Exact E (LinearMap.range E).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  rw [LinearMap.baseChange_comp]
  refine kernel_cokernel_exact _ (E.baseChange S) _ ?_ ?_ ?_ ?_ h
  · exact Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.ker E).subtype
      Subtype.val_injective
  · exact Module.Flat.lTensor_exact S hi
  · exact Module.Flat.lTensor_exact S hq
  · exact LinearMap.baseChange_surjective S (LinearMap.range E).mkQ_surjective

theorem kernel_cokernel_padic (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] (E : Module.End ℤ_[p] M)
    (h : Function.Bijective ((LinearMap.range (E.baseChange ℚ_[p])).mkQ.comp
      (LinearMap.ker (E.baseChange ℚ_[p])).subtype)) :
    Function.Bijective (((LinearMap.range E).mkQ.comp (LinearMap.ker E).subtype).baseChange ℚ_[p]) :=
  kernel_cokernel_baseChange ℚ_[p] E h

end Q484.Signed
