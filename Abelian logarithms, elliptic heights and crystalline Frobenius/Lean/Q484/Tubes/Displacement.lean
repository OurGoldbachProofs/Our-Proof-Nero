import Mathlib

namespace Q484.Tubes

/-- The marked contribution is linear in the real label. -/
lemma marked_displacement {d : ℕ} (b x y : Fin d → ℝ) (a t δ B : ℝ)
    (hb : ∀ k, |b k| ≤ B) (hB : 0 ≤ B)
    (ht : |a-t| ≤ δ) (hxy : dist x y ≤ δ) :
    dist (x + a • b) (y + t • b) ≤ (1+B) * δ := by
  have hδ := (abs_nonneg _).trans ht
  apply (dist_pi_le_iff (by positivity : 0 ≤ (1+B) * δ)).mpr
  intro k
  have hx := (dist_pi_le_iff hδ).mp hxy k
  rw [Real.dist_eq] at hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
  rw [show x k + a * b k - (y k + t * b k) = (x k-y k)+(a-t)*b k by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hm := mul_le_mul ht (hb k) (abs_nonneg _) hδ
  linarith

lemma marked_phase_bound {d : ℕ} (b : Fin d → ℝ) (a B : ℝ)
    (hb : ∀ k, |b k| ≤ B) (ha : |a| ≤ 1) :
    ∀ k, |(a • b) k| ≤ B := by
  intro k
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hb k)

end Q484.Tubes
