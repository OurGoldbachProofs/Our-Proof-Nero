import Mathlib

namespace Q484.Signed

variable {K ι : Type} [NormedField K] [Fintype ι]

theorem cm_shear_fixed_bound (P : ι → Polynomial (MvPolynomial ι K)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i k d, ‖((P i).coeff k).coeff d‖ ≤ B := by
  classical
  let A (i : ι) (k : ℕ) := ∑ d ∈ ((P i).coeff k).support,
    ‖((P i).coeff k).coeff d‖
  let D (i : ι) := ∑ k ∈ (P i).support, A i k
  have hA (i : ι) (k : ℕ) : 0 ≤ A i k := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD (i : ι) : 0 ≤ D i := Finset.sum_nonneg fun k _ => hA i k
  have h0 : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  refine ⟨1 + ∑ i, D i, le_add_of_nonneg_right h0, ?_⟩
  intro i k d
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (Finset.single_le_sum (f := D) (fun j _ => hD j) (Finset.mem_univ i))
  by_cases hk : k ∈ (P i).support
  · refine le_trans ?_ (Finset.single_le_sum (f := A i) (fun j _ => hA i j) hk)
    by_cases hd : d ∈ ((P i).coeff k).support
    · exact Finset.single_le_sum (f := fun e => ‖((P i).coeff k).coeff e‖)
        (fun _ _ => norm_nonneg _) hd
    · rw [MvPolynomial.mem_support_iff,not_not] at hd
      rw [hd,norm_zero]
      exact hA i k
  · rw [Polynomial.mem_support_iff,not_not] at hk
    simpa [hk] using hD i

end Q484.Signed
