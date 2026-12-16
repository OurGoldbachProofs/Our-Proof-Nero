import Q484.Stopping.IntegralRetract
import Q484.Stopping.ReduceMap
import Q484.Criterion.FrequencyRegisters

namespace Q484.Stopping
open Q484.Main Q484.Criterion Q484.Upper Module
open scoped Classical
variable {κ : Type} [Fintype κ] {N w : ℕ} [NeZero N]

theorem node_split (F : Set (κ → ℤ)) (B : Basis (Fin w) ℤ (integralSolutions F)) :
    ∃ (f : (Fin w → ZMod N) →+ (κ → ZMod N)) (r : (κ → ZMod N) →+ (Fin w → ZMod N)),
      Function.LeftInverse r f ∧
      f.range = (integralSolutions F).toAddSubgroup.map (reduceIntegral N) ∧
      ∀ x : Fin w → ℤ, f (reduceIntegral N x) = reduceIntegral N (B.equivFun.symm x).val := by
  obtain ⟨p,hp⟩ := integral_retract F
  obtain ⟨f,hf⟩ := reduce_map N ((integralSolutions F).subtype.comp B.equivFun.symm.toLinearMap)
  obtain ⟨r,hr⟩ := reduce_map N (B.equivFun.toLinearMap.comp p)
  have he (x : Fin w → ℤ) :
      f (reduceIntegral N x) = reduceIntegral N (B.equivFun.symm x).val := hf x
  have onto (x : Fin w → ZMod N) : ∃ y, reduceIntegral N y = x := by
    choose y hy using fun i => ZMod.intCast_surjective (x i)
    exact ⟨y,funext hy⟩
  refine ⟨f,r,?_,?_,he⟩
  · intro x
    obtain ⟨y,rfl⟩ := onto x
    rw [he,hr]
    change reduceIntegral N (B.equivFun (p (B.equivFun.symm y).val)) = _
    rw [hp,LinearEquiv.apply_symm_apply]
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨_,(B.equivFun.symm y).property,(he y).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      let a : integralSolutions F := ⟨x,hx⟩
      refine ⟨reduceIntegral N (B.equivFun a),?_⟩
      rw [he,LinearEquiv.symm_apply_apply]

end Q484.Stopping
