import Q484.Upper.PhysicalCard

namespace Q484.Upper

theorem towerCard {T Y P G J I : Type*} [Fintype T] [Fintype Y] [Fintype P]
    [Fintype G] [Fintype J] [Fintype I] [DecidableEq I] (p : P ≃ Y) :
    Fintype.card (T × Y × (I → J × G)) =
      Fintype.card (P × ((T × (I → G)) × (I → J))) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_congr p, mul_pow]
  ac_rfl

end Q484.Upper

