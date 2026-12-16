import Mathlib

namespace Q484.Signed

/-- Discard a summand on which the augmentation acts surjectively. -/
theorem local_cokernel_split {K D U V Q : Type*} [Field K]
    [AddCommGroup D] [Module K D] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
    (E : Module.End K D) (π : D →ₗ[K] Q) (hs : Function.Surjective π)
    (hk : LinearMap.ker π = LinearMap.range E)
    (T : Module.End K U) (R : Module.End K V)
    (hR : Function.Surjective R) (e : D ≃ₗ[K] U × V)
    (he : ∀ x, e (E x) = (T (e x).1, R (e x).2)) :
    Nonempty ((U ⧸ LinearMap.range T) ≃ₗ[K] Q) := by
  let f := π.comp (e.symm.toLinearMap.comp (LinearMap.inl K U V))
  have hf (u : U) : f u = π (e.symm (u,0)) := rfl
  have hzero (x : D) : π (E x) = 0 :=
    LinearMap.mem_ker.mp (hk.symm ▸ (show E x ∈ LinearMap.range E from ⟨x,rfl⟩))
  have ker : LinearMap.ker f = LinearMap.range T := by
    ext u
    rw [LinearMap.mem_ker, hf, ← LinearMap.mem_ker, hk]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨(e x).1,?_⟩
      have eq := congrArg e hx
      rw [he,e.apply_symm_apply] at eq
      exact congrArg Prod.fst eq
    · rintro ⟨v,rfl⟩
      refine ⟨e.symm (v,0),e.injective ?_⟩
      simp [he]
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨x,rfl⟩ := hs q
    obtain ⟨v,hv⟩ := hR (e x).2
    have eq : e.symm ((e x).1,0) = x - E (e.symm (0,v)) := by
      apply e.injective
      apply Prod.ext <;> simp [he,hv]
    refine ⟨(e x).1,?_⟩
    rw [hf,eq,map_sub,hzero,sub_zero]
  rw [← ker]
  exact ⟨f.quotKerEquivOfSurjective surj⟩

end Q484.Signed

