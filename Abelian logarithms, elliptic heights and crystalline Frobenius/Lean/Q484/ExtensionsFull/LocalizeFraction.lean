import Q484.Smooth.GlobalShiftRankBudget
namespace Q484.ExtensionsFull
open Q484.Smooth

/-- A rank fraction in the full jet register suffices. The count of
exceptional group elements is only a numerical parameter. -/
theorem localized_fraction {G : Type} [Fintype G] {r d J rank : ℕ}
    (hr : 0 < r) (hg : 2 * r^8 ≤ Fintype.card G)
    (hk : rank * (2 * r^8) ≤ Fintype.card (JetIndex d J × G)) :
    rank ≤ (Fintype.card G / r^8) * (jetIndices d J).card := by
  have hj : (jetIndices d J).card = Fintype.card (JetIndex d J) := by
    have hc := Fintype.card_congr (globalJetOrder Unit d J)
    simpa using hc.symm
  rw [hj]
  rw [Fintype.card_prod] at hk
  have hp : 0 < r^8 := by positivity
  have he := Nat.mod_add_div (Fintype.card G) (r^8)
  have hm := Nat.mod_lt (Fintype.card G) hp
  have h : Fintype.card G ≤ 2 * (r^8 * (Fintype.card G / r^8)) := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*r^8 by positivity)
  calc
    _ ≤ _ := hk
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = _ := by ring
end Q484.ExtensionsFull
