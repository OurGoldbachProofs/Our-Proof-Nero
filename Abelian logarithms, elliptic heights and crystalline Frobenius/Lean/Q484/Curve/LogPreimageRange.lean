import Q484.Curve.Integration

namespace Q484.Curve
open Module

theorem logPreimage_range_univ {B A V E L : Type*} [AddCommGroup A] [AddCommGroup B]
    [Field L] [AddCommGroup V] [Module L V] [AddCommGroup E] [Module L E]
    (i : B →+ A) (log : A →+ V) (trans : V ≃ₗ[L] E)
    (full : Submodule.span L (Set.range fun x => trans (log (i x))) = ⊤) :
    logPreimage i.range log L = Set.univ := by
  let U := Submodule.span L (log '' (i.range : Set A))
  have h : Submodule.span L (Set.range fun x => trans (log (i x))) ≤
      U.comap trans.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change trans.symm (trans (log (i x))) ∈ U
    rw [trans.symm_apply_apply]
    exact Submodule.subset_span ⟨i x,⟨x,rfl⟩,rfl⟩
  rw [full] at h
  apply Set.eq_univ_of_forall
  intro x
  have hx : trans.symm (trans (log x)) ∈ U := h (show trans (log x) ∈ (⊤ : Submodule L E) from trivial)
  rw [trans.symm_apply_apply] at hx
  exact hx

end Q484.Curve


