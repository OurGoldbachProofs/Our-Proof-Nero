import Q484.Criterion.FrequencyRegisters

namespace Q484.Upper
open Q484.Criterion
open scoped Classical

variable {G : Type} [AddCommGroup G] (S : AddSubgroup G) (γ : G ≃+ G)

noncomputable def latticeLabel : Multiplicative S ≃ S.map γ.toAddMonoidHom where
  toFun t := ⟨γ t.toAdd.val, t.toAdd.val, t.toAdd.property, rfl⟩
  invFun t := Multiplicative.ofAdd ⟨γ.symm t.val, by
    obtain ⟨x,hx,he⟩ := t.property
    change γ x = t.val at he
    rw [← he, γ.symm_apply_apply]
    exact hx⟩
  left_inv t := by
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (γ.symm_apply_apply _)
  right_inv t := Subtype.ext (γ.apply_symm_apply _)

theorem latticeIndex [Finite G] :
    (S.map γ.toAddMonoidHom).index = S.index := by
  have hc : Nat.card S = Nat.card (S.map γ.toAddMonoidHom) :=
    Nat.card_congr ((Multiplicative.ofAdd : S ≃ Multiplicative S).trans (latticeLabel S γ))
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥S))
  conv => lhs; rw [hc]
  rw [AddSubgroup.index_mul_card, AddSubgroup.index_mul_card]

theorem latticeRegisters {κ : Type} [Fintype κ] [DecidableEq κ]
    {N m b w : ℕ} [NeZero N] (S₀ : AddSubgroup (κ → ZMod N))
    (g : (κ → ZMod N) ≃+ (κ → ZMod N)) (hm : S₀.index = m)
    (f : (Fin w → ZMod N) →+ (κ → ZMod N))
    (r : (κ → ZMod N) →+ (Fin w → ZMod N))
    (hr : Function.LeftInverse r f)
    (hb : FrequencyBudget (S₀.map g.toAddMonoidHom) f.range b) :
    let S := S₀.map g.toAddMonoidHom
    let T := (S ⊓ f.range).comap S.subtype
    S.index = m ∧ b ≤ (S ⊔ f.range).index ∧
    N ^ Fintype.card κ = Nat.card (S ⧸ T) * (S ⊔ f.range).index * N ^ w := by
  intro S T
  have hi : S.index = m := (latticeIndex S₀ g).trans hm
  have h := frequencyRegisters S f r hr hi hb
  refine ⟨hi,h.1,?_⟩
  rw [Nat.mul_assoc, h.2.2.1, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end Q484.Upper
