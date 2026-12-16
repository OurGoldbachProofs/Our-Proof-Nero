import Q484.PositiveSection.Affine

namespace Q484.Projection
open Q484.PositiveSection

variable {F B I J : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
  [Fintype I] [Fintype J]

theorem bounded_product (z : I → B) (M : ℕ) (s : J → B) (c : J → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (s j)) * frame z φ ^ M‖ ≤ C)
    (b : B) (φ : B →ₐ[F] ℂ) {T r : ℝ} (hT : 1 ≤ T) (hr : 1 ≤ r)
    (d : ℕ) (hz : ∀ i, ‖φ (z i)‖ ≤ T * r ^ d)
    (hb : ‖φ b‖ ≤ T * r ^ d) :
    ‖∑ j, c j * φ (b * s j)‖ ≤
      T * (C * (1 + Fintype.card I * T)^M) * r^(d * (M+1)) := by
  have ht : 0 ≤ T := by linarith
  have hr' : 0 ≤ r := by linarith
  have hsum : 1 + ∑ i, ‖φ (z i)‖ ≤ (1 + Fintype.card I * T) * r^d := by
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz i)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add (one_le_pow₀ hr) ha
  have hmul : (∑ j, c j * φ (b * s j)) = φ b * ∑ j, c j * φ (s j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
  rw [hmul, norm_mul]
  refine (mul_le_mul hb ((combination_growth z M s c hs φ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum M) hC))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow, Nat.mul_add, Nat.mul_one, pow_add, pow_mul]
  exact le_of_eq (by ring)

end Q484.Projection
