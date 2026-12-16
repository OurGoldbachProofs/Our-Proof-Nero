import Q484.Local.SumGrid

namespace Q484.Local

/-- A group of at most c rows may be discarded completely within the rank budget. -/
theorem groupRankZero {F G I D : Type} [Field F] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {t : G → ℕ}
    (idx : I ≃ Σ g, Fin (t g) × D) (c : ℕ) (hc : ∀ g, t g ≤ c) :
    ∃ C : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      (∀ g, (1 - C g).rank ≤ c * Fintype.card D) ∧
      (1 - sumGrid idx C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      sumGrid idx C = 0 := by
  have hsize (g : G) : Fintype.card (Fin (t g) × D) ≤ c * Fintype.card D := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (hc g)
  refine ⟨fun _ => 0, fun g => (Matrix.rank_le_card_width _).trans (hsize g), ?_, ?_⟩
  · refine (Matrix.rank_le_card_width _).trans ?_
    rw [Fintype.card_congr idx, Fintype.card_sigma]
    exact Finset.sum_le_sum (fun g _ => hsize g)
  · ext i j
    exact sumGrid_entry idx (fun _ => 0) (fun x : F => x = 0) rfl
      (fun _ _ _ => rfl) i j

end Q484.Local
