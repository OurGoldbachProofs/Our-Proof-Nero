import Q484.Smooth.MultiJet

namespace Q484.General
open Q484.Smooth Fintype

theorem replacement_cost (Λ T R G : Type) [Fintype Λ] [Fintype T] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype G] (d J : ℕ) {bad u b : ℕ}
    (h : bad * u ≤ card (JetIndex d J × G) * b) :
    card Λ * (card T * (card R * bad *
      card (JetIndex d J × G) ^ (card R - 1))) * u ≤
    card (Λ × ((T × (R → G)) × (R → JetIndex d J))) * (card R * b) := by
  rw [Fintype.card_prod] at h
  have hp : 1 ≤ card R := Fintype.card_pos
  have he : (card (JetIndex d J) * card G) ^ (card R - 1) *
      (card (JetIndex d J) * card G) =
      card (JetIndex d J) ^ card R * card G ^ card R := by
    rw [← pow_succ, Nat.sub_add_cancel hp, mul_pow]
  simp only [Fintype.card_prod, Fintype.card_fun]
  calc
    _ = card Λ * card T * card R *
        (card (JetIndex d J) * card G) ^ (card R - 1) * (bad * u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = card Λ * card T * card R * b *
        ((card (JetIndex d J) * card G) ^ (card R - 1) *
          (card (JetIndex d J) * card G)) := by ring
    _ = _ := by rw [he]; ring

end Q484.General


