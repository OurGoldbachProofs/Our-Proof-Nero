import Q484.Arch.Section
import Q484.Arch.Taylor
import Q484.Arch.Dyadic

namespace Q484.Arch

/-- Pointwise estimate on the complex thickening. Combine the additive
and vector exponents into z before truncating. -/
theorem character_error (f h u z : ℂ) (M : ℕ) {η C : ℝ}
    (hη : 0 < η) (hh : 4 * η ≤ ‖h‖)
    (hu : ‖u‖ ≤ C * (2 * η) ^ M) (hz : 8 * ‖z‖ ≤ (M : ℝ)) :
    ‖(f * h ^ M - u) / h ^ M *
        (∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℂ)) - f * Complex.exp z‖ ≤
      (C * Real.exp ‖z‖ + 2 * ‖f‖) * (1 / 2 : ℝ) ^ M := by
  let t := ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℂ)
  have ht : ‖t‖ ≤ Real.exp ‖z‖ := (norm_sum_le _ _).trans (expTaylor_coeff_sum z M)
  have he : ‖t - Complex.exp z‖ ≤ (1 / 2 : ℝ) ^ M * 2 := by
    rw [norm_sub_rev]
    exact expTaylor_error z M hz
  have hs := section_division_error f h u M hη hh hu
  have hid (a : ℂ) : a * t - f * Complex.exp z =
      (a - f) * t + f * (t - Complex.exp z) := by ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hs ht (norm_nonneg _) ((norm_nonneg _).trans hs))
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))).trans ?_
  exact le_of_eq (by ring)

/-- The index set and coefficients are fixed for every point of the
thickening. The evaluation weights are allowed to vary with the point. -/
theorem character_polynomial_family {F X ι : Type*} [Field F]
    (σ : F →+* ℂ) (i : F) (hi : σ i = Complex.I) (bits M : ℕ)
    (s : Finset ι) (c : ι → ℂ) (w : X → ι → ℂ)
    (f h u z : X → ℂ) {η C ε : ℝ} (hη : 0 < η)
    (hh : ∀ x, 4 * η ≤ ‖h x‖) (hu : ∀ x, ‖u x‖ ≤ C * (2 * η) ^ M)
    (hz : ∀ x, 8 * ‖z x‖ ≤ (M : ℝ))
    (heval : ∀ x, ∑ j ∈ s, c j * w x j =
      (f x * h x ^ M - u x) / h x ^ M *
        (∑ k ∈ Finset.range M, z x ^ k / (k.factorial : ℂ)))
    (budget : ∀ x, 2 / (2 : ℝ) ^ bits * (∑ j ∈ s, ‖w x j‖) +
      (C * Real.exp ‖z x‖ + 2 * ‖f x‖) * (1 / 2 : ℝ) ^ M ≤ ε) :
    ∃ (d : ι → F) (a b : ι → ℤ),
      (∀ j, (2 : F) ^ bits * d j = (a j : F) + (b j : F) * i) ∧
      (∀ τ : F →+* ℂ, ∑ j ∈ s, ‖τ (d j)‖ ≤
        (∑ j ∈ s, ‖c j‖) + s.card * (2 / (2 : ℝ) ^ bits)) ∧
      ∀ x, ‖(∑ j ∈ s, σ (d j) * w x j) - f x * Complex.exp (z x)‖ ≤ ε := by
  obtain ⟨d, a, b, hd, mass, err⟩ := gaussianDyadic_family σ i hi bits c
  refine ⟨d, a, b, fun j => (hd j).1, ?_, ?_⟩
  · intro τ
    refine (Finset.sum_le_sum (s := s) fun j _ => mass τ j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  · intro x
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ s, c j * w x j) _).trans ?_
    refine le_trans (add_le_add (err s (w x)) ?_) (budget x)
    rw [heval x]
    exact character_error _ _ _ _ M hη (hh x) (hu x) (hz x)

end Q484.Arch
