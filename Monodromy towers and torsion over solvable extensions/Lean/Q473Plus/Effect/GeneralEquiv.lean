import Q473Plus.Effect.GeneralTransfer

namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem general_type_equiv (e : K ≃ₐ[k] L) (h : GeneralType k K) : GeneralType k L := by
  classical
  obtain ⟨⟨s,hs⟩,n,z,D,m,g,hz,hD,hm,hg,reg,regs⟩ := h
  refine ⟨?_,n,e ∘ z,fun i => transfer_derivation e (D i),m,e g,
    e.isTranscendenceBasis hz,?_,hm,(map_ne_zero_iff e e.injective).mpr hg,
    transfer_regular e reg,?_⟩
  · refine ⟨s.image e.toAlgHom,?_⟩
    rw [Finset.coe_image,← IntermediateField.adjoin_map,hs]
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,IntermediateField.mem_top,rfl⟩
  · ext i j
    have eq := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j) hD
    simp only [Matrix.of_apply,Matrix.one_apply] at eq
    simp only [Matrix.of_apply,Function.comp_apply,transfer_derivation_apply,eq,
      Matrix.one_apply]
    split <;> simp
  · intro i
    simpa only [map_mul,Function.comp_apply] using transfer_regular e (regs i)

end Q473Plus.Effect.Atlas
