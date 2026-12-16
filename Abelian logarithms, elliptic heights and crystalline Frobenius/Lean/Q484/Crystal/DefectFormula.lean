import Q484.Crystal.DefectTheorem

namespace Q484.Crystal

variable (F : Type) {K α : Type} [Field F] [Field K] [Algebra F K] [DecidableEq α]
    (p : α → Set K) (h : periodBounds F p)

include h in
theorem period_defect_formula (s : Finset α)
    (hs : ∀ t, periodDefect (periodRank F p) t = 1 ↔ s ⊆ t) (t : Finset α) :
    Algebra.trdeg F (periodField F p t) = ((3 * t.card - (if s ⊆ t then 1 else 0) : ℕ) : Cardinal) := by
  rw [← periodRank_cast F p h t]
  have hb := periodRank_bounds F p h t
  have he := hs t
  unfold periodDefect at he
  split
  · rename_i hst
    have := he.mpr hst
    exact congrArg Nat.cast (show periodRank F p t = 3 * t.card - 1 by omega)
  · rename_i hst
    have := mt he.mp hst
    exact congrArg Nat.cast (show periodRank F p t = 3 * t.card - 0 by omega)

end Q484.Crystal
