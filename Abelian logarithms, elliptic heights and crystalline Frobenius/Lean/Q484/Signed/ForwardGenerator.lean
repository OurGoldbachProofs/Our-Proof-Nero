import Q484.Signed.DualGenerator
import Q484.Signed.TruncatedDual

namespace Q484.Signed

variable {B : Type*} [AddCommGroup B]

theorem discrete_ker_range (σ : B ≃+ B) :
    (discreteGenerator σ).ker = (σ.toAddMonoidHom - AddMonoidHom.id B).ker ∧
    (discreteGenerator σ).range = (σ.toAddMonoidHom - AddMonoidHom.id B).range := by
  constructor
  · ext b
    change σ.symm b - b = 0 ↔ σ b - b = 0
    rw [sub_eq_zero, sub_eq_zero, σ.symm_apply_eq]
    exact eq_comm
  · ext b
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨-σ.symm y, ?_⟩
      change σ (-σ.symm y) - -σ.symm y = σ.symm y - y
      rw [map_neg, σ.apply_symm_apply]
      abel
    · rintro ⟨y, rfl⟩
      refine ⟨-σ y, ?_⟩
      change σ.symm (-σ y) - -σ y = σ y - y
      rw [map_neg, σ.symm_apply_apply]
      abel

private def naturalFinite (K H : AddSubgroup B) : Prop :=
  Finite ((QuotientAddGroup.mk' H).comp K.subtype).ker ∧
    Finite ((B ⧸ H) ⧸ ((QuotientAddGroup.mk' H).comp K.subtype).range)

theorem discrete_forward_finite (σ : B ≃+ B)
    (h : Finite (groupNatural (discreteGenerator σ)).ker ∧
      Finite ((B ⧸ (discreteGenerator σ).range) ⧸ (groupNatural (discreteGenerator σ)).range)) :
    Finite (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).ker ∧
      Finite ((B ⧸ (σ.toAddMonoidHom - AddMonoidHom.id B).range) ⧸
        (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).range) := by
  change naturalFinite (discreteGenerator σ).ker (discreteGenerator σ).range at h
  rw [(discrete_ker_range σ).1, (discrete_ker_range σ).2] at h
  exact h

end Q484.Signed
