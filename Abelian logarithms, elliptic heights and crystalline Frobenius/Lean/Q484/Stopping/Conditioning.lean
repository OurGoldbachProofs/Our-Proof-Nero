import Q484.Stopping.Spacing
import Q484.Stopping.Lagrange

namespace Q484.Stopping

/-- Spacing inside one label, using integrality of the distinguished numerator. -/
theorem integer_spacing (a b u : ℂ) (j : ℤ) (hj : j ≠ 0)
    (he : a - b = u * j) : ‖u‖ ≤ ‖a - b‖ := by
  have hj' : (1 : ℤ) ≤ |j| := by
    have := abs_pos.mpr hj
    omega
  have hcast : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj'
  rw [he, norm_mul, Complex.norm_intCast]
  exact le_mul_of_one_le_right (norm_nonneg _) hcast

/-- L1236. A uniform bound for the inverse row, including factorial scaling.
The label count occurs only in the fine separation term. -/
theorem conditioned_coeff {ι κ : Type*} (s : Finset ι) (labels : Finset κ)
    (label : ι → κ) (node : ι → ℂ) (x u : ℂ) (A B R : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hn : ∀ i ∈ s, ‖node i‖ ≤ R)
    (hl : ∀ i ∈ s, label i ∈ labels)
    (hu : 2 * Real.exp (-A) ≤ ‖u‖)
    (hfreq : ∀ i ∈ s, ∀ j ∈ s, label i = label j → i ≠ j →
      ∃ d : ℤ, d ≠ 0 ∧ node i - node j = u * d)
    (hmin : ∀ i ∈ s, Real.exp (-B) ≤ ‖x - node i‖) (n : ℕ) :
    ‖(n.factorial : ℂ) * (lagrangeRow s node x).coeff n‖ ≤
      n.factorial * (Real.exp (s.card * A + labels.card * B) * (1 + R)^s.card) := by
  rw [norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (lagrangeCoeffBound s node x R _ hR hn ?_ n)
    (Nat.cast_nonneg _)
  apply inverse_product s labels label node x (Real.exp (-A)) A B hA hB hl
  · intro i hi j hj he hne
    obtain ⟨d, hd, heq⟩ := hfreq i hi j hj he hne
    exact hu.trans (integer_spacing _ _ _ d hd heq)
  · intro i _ hi
    simpa only [one_div, Real.exp_neg, inv_inv] using
      one_div_le_one_div_of_le (Real.exp_pos (-A)) hi
  · intro i hi
    simpa only [one_div, Real.exp_neg, inv_inv] using
      one_div_le_one_div_of_le (Real.exp_pos (-B)) (hmin i hi)

end Q484.Stopping
