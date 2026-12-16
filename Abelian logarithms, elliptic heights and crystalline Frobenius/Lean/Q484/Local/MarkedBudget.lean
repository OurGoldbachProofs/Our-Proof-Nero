import Q484.Local.BallPlaces
import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField Module

variable {F : Type} [Field F] [NumberField F] {t : ℕ}

/-- Each full row is charged once across all places. The rows may use
different exceptional primes and different archimedean majorants. -/
theorem markedRowCost (r : Finset (FinitePlace F))
    (f : Fin t → FinitePlace F → ℝ) (a : Fin t → InfinitePlace F → ℝ)
    (Mf : FinitePlace F → ℝ) (Ma : InfinitePlace F → ℝ) (H : ℝ)
    (hf : ∀ l ∈ r, Real.log (Mf l) ≤ ∑ i, f i l)
    (ha : ∀ l, Real.log (Ma l) ≤ ∑ i, a i l)
    (h : ∀ i, coefficientCost r (f i) (a i) ≤ H) :
    coefficientCost r (fun l => Real.log (Mf l)) (fun l => Real.log (Ma l)) ≤ t * H := by
  have h₁ : (∑ l ∈ r, Real.log (Mf l) / finrank ℚ F) ≤
      ∑ i, ∑ l ∈ r, f i l / finrank ℚ F := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hf l hl) (Nat.cast_nonneg _)
  have h₂ : (∑ l : InfinitePlace F, (l.mult : ℝ) / finrank ℚ F * Real.log (Ma l)) ≤
      ∑ i, ∑ l : InfinitePlace F, (l.mult : ℝ) / finrank ℚ F * a i l := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ha l) (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem markedRadiusBudget (r : Finset (FinitePlace F))
    (Mf : FinitePlace F → ℝ) (Ma : InfinitePlace F → ℝ)
    (B : ℕ) (C : ℝ) (hf : ∀ l, 0 < Mf l)
    (hs : ∀ l : FinitePlace F, l ∉ r → l ((2 : F)^B) = 1)
    (hc : coefficientCost r (fun l => Real.log (Mf l)) (fun l => Real.log (Ma l)) ≤ C)
    (hb : ballThreshold F + C ≤ B * Real.log 2) :
    ballThreshold F ≤ (∑ l : InfinitePlace F, (l.mult : ℝ) / finrank ℚ F * Real.log (Ma l)⁻¹) +
      ∑ l ∈ r, Real.log ((l ((2 : F)^B))⁻¹ / Mf l) / finrank ℚ F := by
  have h := finite_integer_binary_cost (K := F) (2^B) (by positivity) r
    (by simpa using hs)
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at h
  have hlog := (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp h
  rw [Finset.sum_div] at hlog
  have eq (l : FinitePlace F) :
      Real.log ((l ((2 : F)^B))⁻¹ / Mf l) / finrank ℚ F =
        -Real.log (l ((2 : F)^B)) / finrank ℚ F - Real.log (Mf l) / finrank ℚ F := by
    rw [Real.log_div (inv_ne_zero ((map_ne_zero l).mpr (pow_ne_zero B (by norm_num)))) (hf l).ne',
      Real.log_inv, sub_div]
  simp only [eq, Finset.sum_sub_distrib, Real.log_inv, mul_neg, Finset.sum_neg_distrib] 
  unfold coefficientCost at hc
  simp only [neg_div, Finset.sum_neg_distrib] at hlog ⊢
  linarith

end Q484.Local

