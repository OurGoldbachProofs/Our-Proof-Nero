import Q484.Readout.GridComplete

namespace Q484.FourierCut
open Q484.Readout Q484.Main

noncomputable def flattenOne (n N : ℕ) [NeZero N] :
    FullGrid (Fin n) N ≃ (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → Fin N) :=
  Equiv.trans
    (show FullGrid (Fin n) N ≃ (Fin 1 → FullGrid (Fin n) N) from
      { toFun := fun x _ => x
        invFun := fun f => f 0
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun i => congrArg f (Subsingleton.elim 0 i) })
    (fullGridFlatten (Fin n) N 1)

@[simp] theorem flattenOne_apply (n N : ℕ) [NeZero N] (x : FullGrid (Fin n) N) :
    flattenOne n N x = fullGridFlatten (Fin n) N 1 (fun _ => x) := rfl

theorem flattenOne_dim (n : ℕ) :
    Fintype.card (Fin 1 × Letter (Fin n)) = n + n * n + 1 := by
  simp only [Letter, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, one_mul]
  exact Nat.add_comm _ _

def flattenOne_elim (n : ℕ) {P : ℕ → Sort*} (h : ∀ g, P (g + 1)) :
    P (Fintype.card (Fin 1 × Letter (Fin n))) :=
  (flattenOne_dim n).symm ▸ h (n + n * n)

end Q484.FourierCut
