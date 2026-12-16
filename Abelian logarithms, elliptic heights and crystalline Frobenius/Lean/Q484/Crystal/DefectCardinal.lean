import Q484.Crystal.DefectField

namespace Q484.Crystal
open Cardinal

variable (F : Type) {K α : Type} [Field F] [Field K] [Algebra F K] (p : α → Set K)

noncomputable def periodRank (s : Finset α) : ℕ := (Algebra.trdeg F (periodField F p s)).toNat

/-- The sole input from the period estimates, expressed without cardinal subtraction. -/
def periodBounds : Prop := ∀ s : Finset α,
    Algebra.trdeg F (periodField F p s) ≤ ((3 * s.card : ℕ) : Cardinal) ∧
    ((3 * s.card : ℕ) : Cardinal) ≤ Algebra.trdeg F (periodField F p s) + 1

variable (h : periodBounds F p)
include h

theorem periodRank_finite (s : Finset α) : Algebra.trdeg F (periodField F p s) < ℵ₀ :=
  (h s).1.trans_lt Cardinal.natCast_lt_aleph0

theorem periodRank_cast (s : Finset α) :
    (periodRank F p s : Cardinal) = Algebra.trdeg F (periodField F p s) :=
  Cardinal.cast_toNat_of_lt_aleph0 (periodRank_finite F p h s)

theorem periodRank_bounds (s : Finset α) :
    periodRank F p s ≤ 3 * s.card ∧ 3 * s.card ≤ periodRank F p s + 1 := by
  obtain ⟨h₁,h₂⟩ := h s
  rw [← periodRank_cast F p h s] at h₁ h₂
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

end Q484.Crystal
