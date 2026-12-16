import Q484.Smooth.MultiJet

namespace Q484.Smooth

theorem jetIndex_card_le_pow (d J : ℕ) : Fintype.card (JetIndex d J) ≤ J ^ d := by
  let f : JetIndex d J → Fin d → Fin J := fun a k =>
    ⟨a.val k, lt_of_le_of_lt (Finset.single_le_sum
      (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) a.property⟩
  have hf : Function.Injective f := by
    intro a b e
    exact Subtype.ext (funext fun k => congrArg Fin.val (congrFun e k))
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

variable (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem globalBoxes_card (d J : ℕ) :
    Fintype.card (α × β → JetIndex d J) ≤ J ^ (d * Fintype.card α * Fintype.card β) := by
  rw [Fintype.card_fun, Fintype.card_prod, Nat.mul_assoc, pow_mul J d]
  exact Nat.pow_le_pow_left (jetIndex_card_le_pow d J) _

theorem globalBoxes_card_pow {d J m C : ℕ} (hJ : J ≤ m ^ C) :
    Fintype.card (α × β → JetIndex d J) ≤ m ^ (C * Fintype.card (α × β × Fin d)) := by
  refine (globalBoxes_card α β d J).trans ?_
  rw [pow_mul m C, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card α * (Fintype.card β * d) = d * Fintype.card α * Fintype.card β by ring]
  exact Nat.pow_le_pow_left hJ _

theorem globalBoxes_card_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {d J m C k₃ : ℕ}
    (e : Fin k₃ ≃ α × β × Fin d) (hJ : J ≤ m ^ C) :
    Fintype.card (α × β → JetIndex d J) ≤ m ^ (C * k₃) := by
  have hk := Fintype.card_congr e
  rw [Fintype.card_fin] at hk
  exact (globalBoxes_card_pow α β (d := d) hJ).trans_eq (by rw [hk])

theorem globalBoxes_card_register {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {d J m C k₃ : ℕ}
    (e : Fin k₃ ≃ α × β) (hJ : J ≤ m ^ C) :
    Fintype.card (α × β → JetIndex d J) ≤ m ^ ((C * d) * k₃) := by
  have hk := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_prod] at hk
  refine (globalBoxes_card α β d J).trans ?_
  rw [hk, Nat.mul_assoc C d, pow_mul m C, Nat.mul_assoc d]
  exact Nat.pow_le_pow_left hJ _

end Q484.Smooth
