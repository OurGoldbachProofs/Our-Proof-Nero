import Q473Plus.DifferenceCriterion

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact

variable {p : ℕ} [Fact p.Prime] {I X G : Type*} [AddCommGroup X]
    [Fintype I] [DecidableEq I] [Group G] [DistribMulAction G X] {n : ℕ}

theorem closed_differences (E : LayerCoordinates p I X)
    (f : (I → ℤ_[p]) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (A : G → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (act : ∀ g v, f ((LayerCoordinates.representation G E g).val.transpose.mulVec v) = A g (f v))
    (h : ℕ) :
    IsClosed (actionDifferences A h f.range : Set ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) := by
  let l : (I → ℤ_[p]) →ₗ[ℤ_[p]] ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :=
    { toAddHom := f.toAddHom
      map_smul' := by
        intro c x
        exact Prod.ext (integral_additive_linear ((AddMonoidHom.fst _ _).comp f) c x)
          (integral_additive_linear ((AddMonoidHom.snd _ _).comp f) c x) }
  rw [← difference_transport E f A act h]
  let M := integralCoinvariants (LayerCoordinates.representation G E).range h
  exact (Submodule.isCompact_of_fg ((IsNoetherian.noetherian M).map l)).isClosed

end Q473Plus
