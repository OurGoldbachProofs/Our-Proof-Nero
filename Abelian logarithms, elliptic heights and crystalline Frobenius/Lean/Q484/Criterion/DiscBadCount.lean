import Q484.Division.ReceivingGrid

namespace Q484.Criterion
open Q484.Readout Q484.Division Finset
open scoped Fin.CommRing

theorem translatedBadCount {G T : Type*} [AddGroup G] [Fintype G] [Fintype T]
    [Nonempty T] {q : ℕ} (accept : G → Prop) [DecidablePred accept] (shift : T → G)
    (h : ∀ y, (univ.filter fun a => ¬ accept (y + shift a)).card * q ≤ Fintype.card T)
    (Φ : Equiv.Perm G) :
    (univ.filter fun y => ¬ accept (Φ y)).card * q ≤ Fintype.card G := by
  have hs := Finset.sum_le_sum (s := (univ : Finset G)) (fun y _ => h y)
  have he (a : T) :
      (∑ y : G, if ¬ accept (y + shift a) then 1 else 0 : ℕ) =
      ∑ y : G, if ¬ accept (Φ y) then 1 else 0 := by
    let f := fun x => if ¬ accept x then (1 : ℕ) else 0
    exact (Equiv.sum_comp (Equiv.addRight (shift a)) f).trans (Equiv.sum_comp Φ f).symm
  simp only [card_filter] at hs ⊢
  rw [← Finset.sum_mul, Finset.sum_comm] at hs
  simp only [he, Finset.sum_const, card_univ, smul_eq_mul] at hs
  rw [mul_assoc, mul_comm (Fintype.card G) (Fintype.card T)] at hs
  exact Nat.le_of_mul_le_mul_left hs Fintype.card_pos

theorem discBadCount {n N q : ℕ} [NeZero N]
    (accept : FullGrid (Fin n) N → Prop) [DecidablePred accept]
    (h : ∀ y, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (Φ : Equiv.Perm (FullGrid (Fin n) N)) :
    (univ.filter fun y => ¬ accept (Φ y)).card * q ≤ Fintype.card (FullGrid (Fin n) N) :=
  translatedBadCount accept (gridTorsionEmbed (Fin n) N) h Φ

end Q484.Criterion
