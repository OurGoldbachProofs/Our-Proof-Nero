import Q484.Criterion.Codimension

namespace Q484.Stopping
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- L1246. The codimension of the sum equals the dimension of the hit. -/
theorem hit_codimension (W C : Submodule K V) (γ : V ≃ₗ[K] V)
    (hc : IsCompl W C) :
    finrank K (V ⧸ (C.map γ.toLinearMap ⊔ W)) =
      finrank K ↥(C.map γ.toLinearMap ⊓ W) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W C
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot] at h
  have he := (C.equivMapOfInjective γ.toLinearMap γ.injective).finrank_eq
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (C.map γ.toLinearMap) W
  have hq := (C.map γ.toLinearMap ⊔ W).finrank_quotient_add_finrank
  omega

theorem hit_finrank (W C : Submodule K V) (γ : V ≃ₗ[K] V)
    (hc : IsCompl W C)
    (hit : ∃ v : W, v ≠ 0 ∧ v.val ∈ C.map γ.toLinearMap) :
    1 ≤ finrank K (V ⧸ (C.map γ.toLinearMap ⊔ W)) := by
  rw [hit_codimension W C γ hc]
  obtain ⟨v, hv, hm⟩ := hit
  apply Module.finrank_pos_iff.mpr
  refine ⟨⟨⟨v.val, hm, v.property⟩, 0, ?_⟩⟩
  intro he
  have hval := congrArg Subtype.val he
  exact hv (Subtype.ext hval)

theorem hit_index [Finite K] (W C : Submodule K V) (γ : V ≃ₗ[K] V)
    (hc : IsCompl W C)
    (hit : ∃ v : W, v ≠ 0 ∧ v.val ∈ C.map γ.toLinearMap) :
    Nat.card K ≤ Nat.card (V ⧸ (C.map γ.toLinearMap ⊔ W)) := by
  conv_rhs => rw [Module.natCard_eq_pow_finrank (K := K)]
  simpa only [pow_one] using Nat.pow_le_pow_right (Nat.card_pos (α := K))
    (hit_finrank W C γ hc hit)

end Q484.Stopping


