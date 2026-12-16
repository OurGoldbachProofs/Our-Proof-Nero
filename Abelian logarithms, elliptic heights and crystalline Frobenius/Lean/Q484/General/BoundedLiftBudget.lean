import Q484.General.BoundedLift

namespace Q484.General
open Q484.Criterion Fintype

theorem boundedLiftBudget {D G T J W F : Type} [Field F] [Fintype D] [Fintype G]
    [DecidableEq D] [DecidableEq G] {k n q c : ℕ} (m : ℕ)
    (lift : W → BoundedAlphabet (T × J) k m → Matrix (D × G) (D × G) F)
    (places : Finset W) (U₀ corr : Matrix (D × G) (D × G) F)
    (bad : ↥places → ℕ) (hn : 0 < n) (hq : n ≤ q)
    (hl : ∀ v : ↥places, ∀ i, (lift v.val i).rank ≤
      bad v * card D + (1-U₀).rank + (1-corr).rank)
    (hb : ∀ v, bad v * q ≤ card G)
    (hc : (1-U₀).rank * n ≤ card (D × G) * c) :
    let limit := card (D × G) * (1+c) / n
    (∀ v ∈ places, ∀ i, (boundedLift m lift v i).rank ≤ limit + (1-corr).rank) ∧
      limit * n ≤ card (D × G) * (1+c) := by
  intro limit
  refine ⟨boundedLiftRank m lift places U₀ corr (fun v => bad v * card D) hl ?_,
    Nat.div_mul_le_self _ _⟩
  intro v
  apply (Nat.le_div_iff_mul_le hn).mpr
  rw [Nat.add_mul, Nat.mul_add (card (D × G)), Nat.mul_one]
  refine Nat.add_le_add ?_ hc
  rw [Nat.mul_comm (bad v), Nat.mul_assoc, Fintype.card_prod]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hq).trans (hb v))

end Q484.General
