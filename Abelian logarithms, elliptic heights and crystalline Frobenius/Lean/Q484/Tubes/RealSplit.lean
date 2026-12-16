import Q484.Tubes.Split

namespace Q484.Tubes

/-- Choose a real coordinate chart with the prescribed final axis. -/
theorem exists_real_split {g : ℕ} {v : Fin (g + 1) → ℝ} (hv : v ≠ 0) :
    ∃ e : (Fin (g + 1) → ℝ) ≃L[ℝ] ((Fin g → ℝ) × ℝ), e v = (0, 1) :=
  exists_split_field (K := ℝ) (by rw [Module.finrank_pi, Fintype.card_fin]) hv

end Q484.Tubes
