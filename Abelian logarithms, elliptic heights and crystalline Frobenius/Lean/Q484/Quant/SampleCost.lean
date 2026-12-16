import Q484.Readout.PowerDisc
import Q484.Tensor.ActualCost
import Q484.Quant.DivisionCost

namespace Q484.Quant
open Q484.Readout NumberField Module FractionalIdeal

/-- The grid cost uses the unpowered entry ideal only once. -/
theorem sample_disc_cost {F J I : Type} [Field F] [NumberField F] [Fintype J] [Fintype I]
    {m k e : ℕ} {B : ℝ} (hm : 0 < m) (hB : B ≤ (m : ℝ))
    (h : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m ^ k : ℕ) : ℝ) ^ e)
    (q t : ℕ) (ht : 0 < t) (T : J → F) (A : I → F) (x : I → Fin t → J)
    (hx : ∀ i, A i = ∏ r, T (x i r)) {H cost : ℝ}
    (height : ∀ hT : ∃ j, T j ≠ 0, Real.logb 2 (absNorm (shiftFraction 0 T hT) : ℝ) /
      (finrank ℚ F : ℝ) ≤ H)
    (budget : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q + t * H ≤ cost)
    (hA : ∃ i, A i ≠ 0) : discCost (shiftFraction q A hA) ≤ cost := by
  have hT : ∃ j, T j ≠ 0 := by
    obtain ⟨i,hi⟩ := hA
    refine ⟨x i ⟨0,ht⟩,fun he => hi ?_⟩
    rw [hx]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,ht⟩ : Fin t)) he
  refine (power_discCost q t T A x hx hT hA).trans (le_trans ?_ budget)
  exact add_le_add (add_le_add (division_binary_cost F hm hB h) le_rfl)
    (mul_le_mul_of_nonneg_left (height hT) (Nat.cast_nonneg t))

open Q484.Smooth Q484.Tensor

theorem matrix_sample_disc_cost {F U V I : Type} [Field F] [NumberField F]
    [Fintype U] [Fintype V] [Fintype I] {m k e : ℕ} {B : ℝ}
    (hm : 0 < m) (hB : B ≤ (m : ℝ))
    (h : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m ^ k : ℕ) : ℝ) ^ e)
    (q t : ℕ) (ht : 0 < t) (M : Matrix U V F) (A : I → F) (x : I → Fin t → U × V)
    (hx : ∀ i, A i = ∏ r, M (x i r).1 (x i r).2)
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥) (clears : ∀ i j, IdealClears G (M i j))
    {cost : ℝ}
    (budget : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (hA : ∃ i, A i ≠ 0) : discCost (shiftFraction q A hA) ≤ cost := by
  have hM : ∃ j : U × V, M j.1 j.2 ≠ 0 := by
    obtain ⟨i,hi⟩ := hA
    refine ⟨x i ⟨0,ht⟩,fun he => hi ?_⟩
    rw [hx]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,ht⟩ : Fin t)) he
  apply (power_discCost q t (fun j : U × V => M j.1 j.2) A x hx hM hA).trans
  apply actualSingleCost G hG M clears q t cost _ hM
  exact (add_le_add (add_le_add (division_binary_cost F hm hB h) le_rfl) le_rfl).trans budget

end Q484.Quant

