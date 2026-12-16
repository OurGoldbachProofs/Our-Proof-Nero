import Q473Plus.Exact.CornerRepresentation
import Q473Plus.Exact.SimpleQuotient
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))

noncomputable def cornerEval : CornerEnd P →ₐ[ℚ_[p]] Module.End ℚ_[p] (LinearMap.range P) where
  toFun a := a.toLinearMap
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' := fun _ => rfl

theorem corner_simple (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    {I : Type} (W : I → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ i, simpleUnder (transposeDual H) ⊤ (W i))
    (cover : ⨆ i, W i = ⊤) :
    ∃ (J : Type) (Y : J → Submodule ℚ_[p] (LinearMap.range P)), (⨆ j, Y j) = ⊤ ∧
      ∀ j, simpleUnder ((cornerEval P).toMonoidHom.comp (cornerRepresentation H P proj comm)) ⊤ (Y j) := by
  refine ⟨_,simple_quotient (transposeDual H) _ P.rangeRestrict
    (fun x => ⟨x.val,Subtype.ext (corner_fix P x proj)⟩) ?_ W cover simple⟩
  intro g x
  apply Subtype.ext
  change P (rationalTranspose H g⁻¹ x) = (cornerAction H P g⁻¹ (P.rangeRestrict x)).val
  rw [corner_apply H P proj comm,comm]
  rfl
end Q473Plus.Exact
