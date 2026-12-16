import Mathlib

namespace Q484.Signed

variable {K U V D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]

/-- On the zero block the natural map is the identity, and the invertible
    block contributes neither kernel nor cokernel. -/
theorem localNatural (T : Module.End K U) (R : Module.End K V) (E : Module.End K D)
    (e : D ≃ₗ[K] U × V) (hT : T = 0) (hR : Function.Bijective R)
    (he : ∀ x, e (E x) = (T (e x).1, R (e x).2)) :
    Function.Bijective ((LinearMap.range E).mkQ.comp (LinearMap.ker E).subtype) := by
  have h (x : D) : e (E x) = (0, R (e x).2) := by rw [he, hT, LinearMap.zero_apply]
  have hk (x : D) : x ∈ LinearMap.ker E ↔ (e x).2 = 0 := by
    rw [LinearMap.mem_ker, ← e.injective.eq_iff, h, map_zero]
    change (0, R (e x).2) = ((0 : U), (0 : V)) ↔ _
    constructor
    · intro hx
      apply hR.1
      rw [map_zero]
      exact congrArg Prod.snd hx
    · intro hx
      rw [hx, map_zero]
  have him (x : D) : (LinearMap.range E).mkQ x = 0 ↔ (e x).1 = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      rw [h]
    · intro hx
      obtain ⟨v,hv⟩ := hR.2 (e x).2
      refine ⟨e.symm (0,v), e.injective ?_⟩
      rw [h, e.apply_symm_apply]
      exact Prod.ext hx.symm hv
  constructor
  · intro a b hab
    change (LinearMap.range E).mkQ a.val = (LinearMap.range E).mkQ b.val at hab
    have hsub := (him (a.val - b.val)).mp (by rw [map_sub, hab, sub_self])
    rw [map_sub, Prod.fst_sub, sub_eq_zero] at hsub
    apply Subtype.ext
    apply e.injective
    exact Prod.ext hsub (((hk a.val).mp a.property).trans ((hk b.val).mp b.property).symm)
  · intro q
    obtain ⟨x,rfl⟩ := (LinearMap.range E).mkQ_surjective q
    let y := e.symm ((e x).1, 0)
    have hy : e y = ((e x).1, 0) := e.apply_symm_apply _
    refine ⟨⟨y, (hk y).mpr (by rw [hy])⟩, ?_⟩
    change (LinearMap.range E).mkQ y = (LinearMap.range E).mkQ x
    rw [← sub_eq_zero, ← map_sub, him, map_sub, hy, Prod.fst_sub]
    exact sub_self _

end Q484.Signed
