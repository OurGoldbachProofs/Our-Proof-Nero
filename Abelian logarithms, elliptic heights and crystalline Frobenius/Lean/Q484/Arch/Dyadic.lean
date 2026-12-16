import Q484.Smooth.Round

namespace Q484.Arch

/- Lines 866–868. Use the same denominator for all coefficients, and allow
   arbitrary complex weights (e.g. monomial values or extracted jets). -/
private theorem dyadicExists (bits : ℕ) (z : ℂ) :
    ∃ w : ℂ, (∃ a b : ℤ, (2 : ℂ) ^ bits * w = (a : ℂ) + b * Complex.I) ∧
      ‖z - w‖ ≤ 2 / (2 : ℝ) ^ bits :=
  Q484.Smooth.gaussianDyadicRound (RingHom.id ℂ) Complex.I rfl bits z

noncomputable def gaussianDyadic (bits : ℕ) (z : ℂ) : ℂ :=
  Classical.choose (dyadicExists bits z)

theorem gaussianDyadic_den (bits : ℕ) (z : ℂ) :
    ∃ a b : ℤ, (2 : ℂ) ^ bits * gaussianDyadic bits z = (a : ℂ) + b * Complex.I :=
  (Classical.choose_spec (dyadicExists bits z)).1

theorem gaussianDyadic_error (bits : ℕ) (z : ℂ) :
    ‖gaussianDyadic bits z - z‖ ≤ 2 / (2 : ℝ) ^ bits := by
  rw [norm_sub_rev]
  exact (Classical.choose_spec (dyadicExists bits z)).2

theorem gaussianDyadic_norm (bits : ℕ) (z : ℂ) :
    ‖gaussianDyadic bits z‖ ≤ ‖z‖ + 2 / (2 : ℝ) ^ bits := by
  linarith [norm_sub_norm_le (gaussianDyadic bits z) z, gaussianDyadic_error bits z]

variable {ι : Type*}

theorem gaussianDyadic_sum_error (s : Finset ι) (c w : ι → ℂ) (bits : ℕ) :
    ‖∑ j ∈ s, (gaussianDyadic bits (c j) - c j) * w j‖ ≤
      2 / (2 : ℝ) ^ bits * ∑ j ∈ s, ‖w j‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (gaussianDyadic_error bits _) (norm_nonneg _)

theorem gaussianDyadic_mass (s : Finset ι) (c : ι → ℂ) (bits : ℕ) :
    ∑ j ∈ s, ‖gaussianDyadic bits (c j)‖ ≤
      (∑ j ∈ s, ‖c j‖) + s.card * (2 / (2 : ℝ) ^ bits) := by
  refine (Finset.sum_le_sum (s := s) fun j _ => gaussianDyadic_norm bits (c j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

theorem gaussianDyadic_family {F : Type*} [Field F] (σ : F →+* ℂ) (i : F)
    (hi : σ i = Complex.I) (bits : ℕ) (c : ι → ℂ) :
    ∃ (d : ι → F) (a b : ι → ℤ), (∀ j,
      (2 : F) ^ bits * d j = (a j : F) + (b j : F) * i ∧
      ‖σ (d j) - c j‖ ≤ 2 / (2 : ℝ) ^ bits) ∧
      (∀ (τ : F →+* ℂ) (j : ι), ‖τ (d j)‖ ≤ ‖c j‖ + 2 / (2 : ℝ) ^ bits) ∧
      ∀ (s : Finset ι) (w : ι → ℂ),
        ‖(∑ j ∈ s, σ (d j) * w j) - ∑ j ∈ s, c j * w j‖ ≤
          2 / (2 : ℝ) ^ bits * ∑ j ∈ s, ‖w j‖ := by
  obtain ⟨d, a, b, hd⟩ := Q484.Smooth.gaussianDyadicRoundFamily σ i hi bits c
  have err (j : ι) : ‖σ (d j) - c j‖ ≤ 2 / (2 : ℝ) ^ bits := by
    rw [norm_sub_rev]
    exact (hd j).2
  refine ⟨d, a, b, fun j => ⟨(hd j).1, err j⟩, ?_, ?_⟩
  · intro τ j
    have hs : i ^ 2 = -1 := by
      apply σ.injective
      rw [map_pow, hi, Complex.I_sq, map_neg, map_one]
    have ht : τ i ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, hs, map_neg, map_one, Complex.I_sq]
    have he := congrArg τ (hd j).1
    have hf := congrArg σ (hd j).1
    simp only [map_mul, map_add, map_intCast, map_pow, map_ofNat, hi] at he hf
    have hn : ‖τ (d j)‖ = ‖σ (d j)‖ := by
      apply mul_left_cancel₀ (norm_ne_zero_iff.mpr
        (pow_ne_zero bits (two_ne_zero : (2 : ℂ) ≠ 0)))
      rw [← norm_mul, ← norm_mul, he, hf]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
      · rw [h]
      · rw [h]
        simpa only [map_add, map_mul, map_intCast, Complex.conj_I] using
          Complex.norm_conj ((a j : ℂ) + (b j : ℂ) * Complex.I)
    rw [hn]
    linarith [norm_sub_norm_le (σ (d j)) (c j), err j]
  · intro s w
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (err j) (norm_nonneg _)

end Q484.Arch
