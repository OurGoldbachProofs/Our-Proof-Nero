import Q484.Readout.Radix

namespace Q484.Readout

open Polynomial
noncomputable section

/-- The shifted Laurent polynomial for a pair of signed digit arrays. -/
def gaussianDigit (d : ℕ) (u v : Fin (2*d+1) → ℤ) : ℂ[X] :=
  digitPoly d u + C Complex.I * digitPoly d v

theorem gaussianDigit_natDegree_le (d : ℕ) (u v : Fin (2*d+1) → ℤ) :
    (gaussianDigit d u v).natDegree ≤ 2*d := by
  unfold gaussianDigit
  exact (natDegree_add_le _ _).trans (max_le (digitPoly_natDegree_le d u)
    ((natDegree_C_mul_le _ _).trans (digitPoly_natDegree_le d v)))

theorem gaussianDigit_integer (d : ℕ) (u v : Fin (2*d+1) → ℤ) :
    ∀ n, ∃ a b : ℤ, (gaussianDigit d u v).coeff n = (a : ℂ) + (b : ℂ) * Complex.I := by
  intro n
  obtain ⟨a, ha⟩ := digitPoly_integer d u n
  obtain ⟨b, hb⟩ := digitPoly_integer d v n
  refine ⟨a, b, ?_⟩
  rw [gaussianDigit, coeff_add, coeff_C_mul, ha, hb, mul_comm Complex.I]

theorem gaussianDigit_eval (d : ℕ) (u v : Fin (2*d+1) → ℤ) (z : ℂ) (hz : z ≠ 0) :
    (gaussianDigit d u v).eval z = z ^ d *
      ∑ i, ((u i : ℂ) + (v i : ℂ) * Complex.I) * z ^ ((i.val : ℤ) - d) := by
  rw [gaussianDigit, eval_add, eval_mul, eval_C, digitPoly_eval d u z hz,
    digitPoly_eval d v z hz]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
end Q484.Readout
