import Q484.Spectral.PolynomialStep


namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {C H : Type} {r : ℕ}

theorem rectangular_round {α β : Type*} (P P' : Matrix α (Fin r) ℂ)
    (Q Q' : Matrix (Fin r) β ℂ) (B ε : ℝ) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hp : ∀ u i, ‖P u i‖ ≤ B) (hq : ∀ i v, ‖Q i v‖ ≤ B)
    (hp' : ∀ u i, ‖P u i - P' u i‖ ≤ ε) (hq' : ∀ i v, ‖Q i v - Q' i v‖ ≤ ε)
    (u : α) (v : β) :
    ‖(P * Q) u v - (P' * Q') u v‖ ≤ r * (ε * B + (B + ε) * ε) := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin r) : ‖P u i * Q i v - P' u i * Q' i v‖ ≤ ε * B + (B + ε) * ε := by
    have hbound : ‖P' u i‖ ≤ B + ε := by
      have ht := norm_sub_le (P u i) (P u i - P' u i)
      rw [sub_sub_cancel] at ht
      exact ht.trans (add_le_add (hp u i) (hp' u i))
    rw [show P u i * Q i v - P' u i * Q' i v =
        (P u i - P' u i) * Q i v + P' u i * (Q i v - Q' i v) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hp' u i) (hq i v) (norm_nonneg _) he)
      (mul_le_mul hbound (hq' i v) (norm_nonneg _) (add_nonneg hb he))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

/- The shift on the diagonal block is the sum of the shifts on the
two factors. No assumption on the size of the rounded factors is needed. -/
theorem polynomialStep_round
    (U : Matrix H H ℂ) (P : Matrix (C × H) (Fin r) ℂ) (Q : Matrix (Fin r) (C × H) ℂ)
    (U' : Matrix H H GaussianInt[X]) (P' : Matrix (C × H) (Fin r) GaussianInt[X])
    (Q' : Matrix (Fin r) (C × H) GaussianInt[X])
    (d e : ℕ) (B ε : ℝ) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hp : ∀ u i, ‖P u i‖ ≤ B) (hq : ∀ i v, ‖Q i v‖ ≤ B)
    (hu' : ∀ i j, ‖U i j - gaussianEval gaussianPlus (d+e) 2 (U' i j)‖ ≤ ε)
    (hp' : ∀ u i, ‖P u i - gaussianEval gaussianPlus d 2 (P' u i)‖ ≤ ε)
    (hq' : ∀ i v, ‖Q i v - gaussianEval gaussianPlus e 2 (Q' i v)‖ ≤ ε)
    (u v : C × H) :
    ‖(wireEnd u.1 v.1 * U u.2 v.2 + (P * Q) u v) -
      gaussianEval gaussianPlus (d+e) 2 (polynomialStep U' P' Q' u v)‖ ≤
      ε + r * (ε * B + (B + ε) * ε) := by
  have hprod := rectangular_round P (P'.map (gaussianEval gaussianPlus d 2))
    Q (Q'.map (gaussianEval gaussianPlus e 2)) B ε hb he hp hq hp' hq' u v
  rw [← gaussianMatrix_mul gaussianPlus d e 2 (by norm_num) P' Q', Matrix.map_apply] at hprod
  have hadd (a b : GaussianInt[X]) : gaussianEval gaussianPlus (d+e) 2 (a + b) =
      gaussianEval gaussianPlus (d+e) 2 a + gaussianEval gaussianPlus (d+e) 2 b := by
    simp [gaussianEval, mul_add]
  unfold polynomialStep
  rw [Matrix.of_apply, hadd, add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ hprod)
  by_cases h : u.1 = v.1
  · simpa [wireEnd, h] using hu' u.2 v.2
  · simpa [wireEnd, h, gaussianEval] using he

end Q484.Spectral
