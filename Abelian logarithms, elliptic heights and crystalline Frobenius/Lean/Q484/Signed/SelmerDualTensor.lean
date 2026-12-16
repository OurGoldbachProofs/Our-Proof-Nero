import Q484.Signed.SelmerRestrictionOrder
import Q484.Signed.PadicAutomatic

namespace Q484.Signed
open scoped TensorProduct
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

abbrev dualCoinv {B : Type*} [AddCommGroup B] (X : B →+ B) :=
  (B →+ AddCircle (1 : ℚ)) ⧸ (selmerDual (AddCircle (1 : ℚ)) X).range

theorem restrictionDual_of_coinvariants {p : ℕ} [Fact p.Prime]
    {B S U : Type*} [AddCommGroup B] [AddCommGroup S] [AddCommGroup U] [Module ℚ_[p] U]
    [Module ℤ_[p] (S →+ AddCircle (1 : ℚ))]
    [Module.Finite ℤ_[p] (S →+ AddCircle (1 : ℚ))]
    (X : B →+ B) [Module ℤ_[p] (dualCoinv X)]
    (res : S →+ X.ker)
    (base : U ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] dualCoinv X)) :
    ∃ f : U →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ))),
      ∀ c : dualCoinv X, f (base.symm ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c)) =
        (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (selmerDual (AddCircle (1 : ℚ)) res
          (selmerCoinvariants (AddCircle (1 : ℚ)) X c)) := by
  let g : dualCoinv X →+ (S →+ AddCircle (1 : ℚ)) :=
    (selmerDual (AddCircle (1 : ℚ)) res).comp
      (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom
  refine ⟨((padicAutomatic p g).baseChange ℚ_[p]).comp base.toLinearMap, ?_⟩
  intro c
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, base.apply_symm_apply,
    LinearMap.baseChange_tmul]
  rfl

end Q484.Signed
