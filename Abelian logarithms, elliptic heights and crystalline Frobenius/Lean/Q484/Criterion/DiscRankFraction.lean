import Q484.Criterion.DiscBadCount

namespace Q484.Criterion
open Q484.Readout Q484.Division Finset
open scoped Fin.CommRing

theorem discRankFraction {n N q c r r₀ r₁ : ℕ} [NeZero N]
    {D : Type} [Fintype D] (accept : FullGrid (Fin n) N → Prop)
    [DecidablePred accept] (Φ : Equiv.Perm (FullGrid (Fin n) N))
    (h : ∀ y, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept (y + gridTorsionEmbed (Fin n) N a)).card * q ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (h₀ : r₀*q ≤ 2*c*Fintype.card (D × FullGrid (Fin n) N))
    (h₁ : r₁*q ≤ 2*c*Fintype.card (D × FullGrid (Fin n) N))
    (hr : r ≤ (univ.filter fun y => ¬ accept (Φ y)).card * Fintype.card D + r₀ + r₁) :
    r*q ≤ (1+4*c)*Fintype.card (D × FullGrid (Fin n) N) := by
  have hb := Nat.mul_le_mul_left (Fintype.card D) (discBadCount accept h Φ)
  rw [← Fintype.card_prod, ← mul_assoc, mul_comm (Fintype.card D)] at hb
  refine (Nat.mul_le_mul_right q hr).trans ?_
  rw [add_mul, add_mul]
  exact (Nat.add_le_add (Nat.add_le_add hb h₀) h₁).trans_eq (by ring)

end Q484.Criterion

