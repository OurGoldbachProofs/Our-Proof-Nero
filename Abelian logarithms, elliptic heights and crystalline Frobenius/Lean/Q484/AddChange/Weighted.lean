import Q484.AddChange.IntegerCost
import Q484.Local.CoefficientHeight

namespace Q484.AddChange
open NumberField Module Q484.Local

variable {F : Type*} [Field F] [NumberField F]

private theorem scaleCost (s : Finset (FinitePlace F)) (u : FinitePlace F → ℝ)
    (w : InfinitePlace F → ℝ) (d : ℝ) :
    coefficientCost s (fun v => d * u v) (fun v => d * w v) =
      d * coefficientCost s u w := by
  unfold coefficientCost
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun v _ => by ring
  · exact Finset.sum_congr rfl fun v _ => by ring

private theorem constantCost (s : Finset (FinitePlace F)) (M : ℕ) (hM : 0 < M) (C : ℝ) :
    coefficientCost s (fun v => Real.log ((v (M : F))⁻¹)) (fun _ => C) ≤
      Real.log M + C := by
  unfold coefficientCost
  rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
  exact add_le_add (integerCost_le M hM s) le_rfl

theorem weighted (s : Finset (FinitePlace F)) (u : FinitePlace F → ℝ)
    (w : InfinitePlace F → ℝ) (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (d C : ℝ) (hd : 0 ≤ d) :
    coefficientCost s (fun v => Real.log ((v (M : F))⁻¹) +
      d * (u v + (Real.log ((v (M : F))⁻¹) + Real.log ((v (N : F))⁻¹))))
      (fun v => C + d * w v) ≤
      Real.log M + C + d * (coefficientCost s u w + (Real.log M + Real.log N)) := by
  rw [coefficientCost_add, scaleCost]
  refine add_le_add (constantCost s M hM C) (mul_le_mul_of_nonneg_left ?_ hd)
  have hm := constantCost s M hM 0
  have hn := constantCost s N hN 0
  have h := add_le_add (le_refl (coefficientCost s u w)) (add_le_add hm hn)
  rw [← coefficientCost_add, ← coefficientCost_add] at h
  simpa only [add_zero] using h

end Q484.AddChange
