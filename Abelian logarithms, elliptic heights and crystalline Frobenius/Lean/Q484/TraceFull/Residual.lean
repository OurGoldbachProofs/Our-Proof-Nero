import Q484.Tensor.Residual

namespace Q484.TraceFull
open NumberField Q484.Spectral
open scoped NumberField

/-- §3.5 and the first summand at line 4760. Each local fit may have
arbitrary coefficients and samples of arbitrary finite size. -/
theorem all_fit_residual {F J L : Type} [Field F] [NumberField F]
    [Fintype L] [Fintype J]
    (places : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖embed v a‖ ≤ 1 → a ∈ R v.val)
    (A : J → F) (T : Ideal (𝓞 F) → L → J → F)
    (q : ℕ) (ξ : F) (P : ℝ) (hq : (q : ℝ) ≤ 2 * P / 3)
    (hξ : ∀ v, ‖embed v ξ‖ ≤ (2 : ℝ) ^ (P / 3))
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (A j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-P)) :
    ∃ c : Ideal (𝓞 F) → L → F, ∀ m ∈ places, m.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R m : Set F) (ξ * (A j - ∑ i, c m i * T m i j)) := by
  classical
  have localResult (v : ↥places) : ∃ c : L → F, ∀ j,
      localMultiple (2 ^ q) (R v.val : Set F)
        (ξ * (A j - ∑ i, c i * T v.val i j)) := by
    obtain ⟨b, hb⟩ := (Set.finite_range
      (fun a : L × J => ‖embed v (T v.val a.1 a.2)‖)).bddAbove
    refine Q484.Tensor.dense_sample_residual (embed v) (hdense v) (ultra v)
      (R v.val) (hr v) Finset.univ A (T v.val) (coeff v) q ξ (max 1 b)
      ((2 : ℝ) ^ (-P)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (by positivity) ?_ ?_ (hfit v)
    · intro i _ j
      exact le_trans (hb ⟨(i, j), rfl⟩) (le_max_right _ _)
    · refine (mul_le_mul_of_nonneg_right (hξ v) (by positivity)).trans ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show P / 3 + -P ≤ -(q : ℝ) by linarith)).trans (htwo v)
  choose c hc using localResult
  refine ⟨fun m => if h : m ∈ places then c ⟨m, h⟩ else 0, ?_⟩
  intro m hm _ j
  simp only [dif_pos hm]
  exact hc ⟨m, hm⟩ j

end Q484.TraceFull
