import Mathlib

namespace Q484.Curve

variable {R : Type*} [CommRing R]

-- Paper lines 4535–4539. Each step uses the quotient by t^5 - t^3 - 1.
theorem theta_pow31 (t : R) (ht : t^5 = t^3 + 1) (h4 : (4 : R) = 0) :
    t^31 = 1 + 2 * t^3 + 2 * t^4 := by
  have p7 : t^7 = 1 + 1 * t^2 + 1 * t^3 := by
    rw [show t^7 = (t^3)^2 * t by ring]
    linear_combination (1 + 1 * t^2) * ht + (0) * h4
  have p15 : t^15 = 2 + 3 * t^1 + 1 * t^2 := by
    rw [show t^15 = (t^7)^2 * t by ring, p7]
    linear_combination (2 + 2 * t^1 + 1 * t^2) * ht + (1 * t^3 + 1 * t^4) * h4
  have p31 : t^31 = 1 + 2 * t^3 + 2 * t^4 := by
    rw [show t^31 = (t^15)^2 * t by ring, p15]
    linear_combination (1) * ht + (1 * t^1 + 3 * t^2 + 3 * t^3 + 1 * t^4) * h4
  exact p31

theorem theta_sub_pow31 (t : R) (ht : t^5 = t^3 + 1) (h4 : (4 : R) = 0) :
    (t - 1)^31 = 1 + 2 * t^2 + 2 * t^3 := by
  have p3 : (t - 1)^3 = 3 + 3 * t^1 + 1 * t^2 + 1 * t^3 := by
    rw [show (t - 1)^3 = ((t - 1)^1)^2 * (t - 1) by ring, pow_one]
    linear_combination (0) * ht + (-1 + -1 * t^2) * h4
  have p7 : (t - 1)^7 = 1 + 1 * t^3 + 2 * t^4 := by
    rw [show (t - 1)^7 = ((t - 1)^3)^2 * (t - 1) by ring, p3]
    linear_combination (6 + 1 * t^1 + 1 * t^2) * ht + (-1 + -2 * t^1 + 1 * t^2 + 2 * t^3 + 1 * t^4) * h4
  have p15 : (t - 1)^15 = 1 * t^2 + 3 * t^3 + 1 * t^4 := by
    rw [show (t - 1)^15 = ((t - 1)^7)^2 * (t - 1) by ring, p7]
    linear_combination (5 + -1 * t^1 + 1 * t^2 + 4 * t^4) * ht + (1) * h4
  have p31 : (t - 1)^31 = 1 + 2 * t^2 + 2 * t^3 := by
    rw [show (t - 1)^31 = ((t - 1)^15)^2 * (t - 1) by ring, p15]
    linear_combination (1 + 6 * t^2 + 5 * t^3 + 1 * t^4) * ht + (1 * t^2 + 1 * t^3) * h4
  exact p31

-- The residue-field input can be stated solely for elements with a right inverse.
theorem residue_pow31 {F : Type*} [Field F] [Fintype F] (card : Fintype.card F = 32)
    (ρ : R →+* F) (ker : ∀ x, ρ x = 0 → ∃ y, x = 2 * y)
    (x z : R) (hx : x * z = 1) : ∃ y, x^31 = 1 + 2 * y := by
  have hn : ρ x ≠ 0 := by
    intro h
    have hh := congrArg ρ hx
    simp [h] at hh
  have hp := FiniteField.pow_card_sub_one_eq_one (ρ x) hn
  rw [card] at hp
  obtain ⟨y, hy⟩ := ker (x^31 - 1) (by rw [map_sub, map_pow, map_one, sub_eq_zero]; exact hp)
  exact ⟨y, by linear_combination hy⟩

private theorem nonsquare_correction (h4 : (4 : R) = 0) (h2 : (2 : R) ≠ 0)
    (red : ∀ x z : R, x * z = 1 → ∃ y, x^31 = 1 + 2 * y)
    (u v a b : R) (hu : u * v = 1) (ha : a * b = 1)
    (hp : u^31 = 1 + 2 * a) : ¬ IsSquare u := by
  rintro ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := red x (x * v) (by rw [← mul_assoc]; exact hu)
  rw [mul_pow, hy] at hp
  have hz : 2 * a = 0 := by linear_combination (y + y^2) * h4 - hp
  apply h2
  calc
    (2 : R) = 2 * (a * b) := by rw [ha, mul_one]
    _ = 0 := by rw [← mul_assoc, hz, zero_mul]

-- Lines 4540–4544. Explicit inverses avoid any basis computation modulo two.
theorem theta_square_independence (t : R) (ht : t^5 = t^3 + 1)
    (h4 : (4 : R) = 0) (h2 : (2 : R) ≠ 0)
    (red : ∀ x z : R, x * z = 1 → ∃ y, x^31 = 1 + 2 * y) :
    ¬ IsSquare t ∧ ¬ IsSquare (t - 1) ∧ ¬ IsSquare (t * (t - 1)) := by
  refine ⟨nonsquare_correction h4 h2 red t (t^2 * (t^2 - 1)) (t^3 * (t + 1))
      (t - 1) ?_ ?_ ?_,
    nonsquare_correction h4 h2 red (t - 1) (t^3 * (t + 1)) (t^2 * (t + 1))
      (t * (t - 1)) ?_ ?_ ?_,
    nonsquare_correction h4 h2 red (t * (t - 1)) (t^2 * (t + 1))
      (t^2 * (t + 1)^2) (t^4 * (t - 1)^2) ?_ ?_ ?_⟩
  · linear_combination ht
  · linear_combination ht
  · rw [theta_pow31 t ht h4]; ring
  · linear_combination ht
  · linear_combination ht
  · rw [theta_sub_pow31 t ht h4]; ring
  · linear_combination ht
  · linear_combination (t^5 - t^3 + 1) * ht
  · rw [mul_pow, theta_pow31 t ht h4, theta_sub_pow31 t ht h4]
    linear_combination ((t^3 + t^4) * (t^2 + t^3)) * h4

end Q484.Curve
