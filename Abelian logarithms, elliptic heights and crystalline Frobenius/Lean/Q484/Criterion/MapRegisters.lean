import Q484.Criterion.FrequencyRegisters
namespace Q484.Criterion
open scoped Classical
variable {G : Type} [AddCommGroup G] (S : AddSubgroup G) (g : G ≃+ G)

def registerRelabel : S ≃ S.map g.toAddMonoidHom where
  toFun t := ⟨g t.val,t.val,t.property,rfl⟩
  invFun y := ⟨g.symm y.val, by
    obtain ⟨x,hx,h⟩ := y.property
    change g x = y.val at h
    rw [← h,g.symm_apply_apply]
    exact hx⟩
  left_inv t := Subtype.ext (g.symm_apply_apply t.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)

theorem registerIndex [Finite G] :
    (S.map g.toAddMonoidHom).index = S.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
  calc
    _ = (S.map g.toAddMonoidHom).index * Nat.card (S.map g.toAddMonoidHom) :=
      congrArg (_ * ·) (Nat.card_congr (registerRelabel S g))
    _ = _ := (S.map g.toAddMonoidHom).index_mul_card.trans S.index_mul_card.symm

end Q484.Criterion
