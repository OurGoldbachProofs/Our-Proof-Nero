import Q484.Smooth.GlobalShiftLetter

namespace Q484.Smooth

theorem globalShift_rank_budget (Λ A R G : Type)
    [Fintype Λ] [Fintype A] [Fintype R] [DecidableEq R] [Fintype G]
    (d J r bad : ℕ)
    (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card R ≤ r^8) :
    4 * r^3 * (Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))) ≤
      Fintype.card (Λ × ((A × (R → G)) × (R → JetIndex d J))) := by
  have hj : (jetIndices d J).card = Fintype.card (JetIndex d J) := by
    have hc := Fintype.card_congr (globalJetOrder Unit d J)
    simpa using hc.symm
  rw [hj]
  simp only [Fintype.card_prod, Fintype.card_fun]
  by_cases h : Fintype.card R = 0
  · simp [h]
  have hb : 4 * r^3 * Fintype.card R * bad ≤ Fintype.card G := by
    have he := (Nat.mul_le_mul_left bad hr).trans hbad
    simpa only [mul_comm bad] using he
  calc
    _ = Fintype.card Λ * (Fintype.card A * ((4 * r^3 * Fintype.card R * bad) *
        Fintype.card (JetIndex d J) * (Fintype.card (JetIndex d J) * Fintype.card G) ^
        (Fintype.card R - 1))) := by ring
    _ ≤ Fintype.card Λ * (Fintype.card A * (Fintype.card G *
        Fintype.card (JetIndex d J) * (Fintype.card (JetIndex d J) * Fintype.card G) ^
        (Fintype.card R - 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)))
    _ = _ := by
      rw [mul_comm (Fintype.card G) (Fintype.card (JetIndex d J)), ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero h), mul_pow]
      ring

end Q484.Smooth


