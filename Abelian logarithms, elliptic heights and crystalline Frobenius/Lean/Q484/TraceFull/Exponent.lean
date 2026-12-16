import Q484.TraceFull.Bound

namespace Q484.TraceFull
open Filter

/-- Section 3.5. The five contributions can be the dyadic precision, the
powered denominator, the field cost, the powered size and the count.
The two budgets for the Lean trace may also be padded by zeroes. -/
theorem uniformTraceExponent {J : ℕ → Type*} (P R : ℕ → ℝ)
    (q denominator fieldCost size count : (n : ℕ) → J n → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < P n) (hr : ∀ᶠ n in atTop, 2 ≤ R n)
    (hcost : ∃ E : ℝ, ∀ᶠ n in atTop, ∀ j : J n,
      q n j ≤ P n * R n ^ E ∧ denominator n j ≤ P n * R n ^ E ∧
      fieldCost n j ≤ P n * R n ^ E ∧ size n j ≤ P n * R n ^ E ∧
      count n j ≤ P n * R n ^ E) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ j : J n,
      q n j + denominator n j + fieldCost n j + size n j + count n j ≤
        P n * R n ^ (B - 1) := by
  obtain ⟨E, hE⟩ := hcost
  refine ⟨max E 0 + 4, by linarith [le_max_right E (0 : ℝ)], ?_⟩
  filter_upwards [hp, hr, hE] with n hn hR h
  have hR0 : 0 < R n := by linarith
  have hc : (5 : ℝ) ≤ R n ^ ((3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact le_trans (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ))
      (pow_le_pow_left₀ (by norm_num) hR 3)
  intro j
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h j
  calc
    _ ≤ P n * R n ^ E * 5 := by linarith only [h₁,h₂,h₃,h₄,h₅]
    _ ≤ P n * R n ^ E * R n ^ ((3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = P n * R n ^ (E + ((3 : ℕ) : ℝ)) := by rw [Real.rpow_add hR0, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hn.le
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R n)
      norm_num
      linarith [le_max_left E (0 : ℝ)]

/-- The model includes all rank and shape constraints through 'valid'.
The embedding sets and the cost data are chosen at each level before D.
The output retains the same model for any subsequent trace or rounding step. -/
theorem chooseTracePrecision {J I : ℕ → Type*} {Z : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Z n)] (P R : ℕ → ℝ) (C : ℝ)
    (q denominator fieldCost size count : (n : ℕ) → J n → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < P n) (hr : ∀ᶠ n in atTop, 2 ≤ R n)
    (hcost : ∃ E : ℝ, ∀ᶠ n in atTop, ∀ j : J n,
      q n j ≤ P n * R n ^ E ∧ denominator n j ≤ P n * R n ^ E ∧
      fieldCost n j ≤ P n * R n ^ E ∧ size n j ≤ P n * R n ^ E ∧
      count n j ≤ P n * R n ^ E)
    (good : (n : ℕ) → J n → I n → Prop)
    (X : (n : ℕ) → J n → I n → Z n)
    (valid : ℝ → (n : ℕ) → (J n → I n → Z n) → Prop)
    (models : ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop, ∃ Y, valid D n Y ∧
      ∀ j σ, good n j σ → ‖X n j σ - Y j σ‖ ≤ (2 : ℝ) ^ (-(P n * R n ^ D)))
    (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, B + C + 3 < D → ∀ᶠ n in atTop,
      0 < P n ∧ 2 ≤ R n ∧
      (∀ j : J n, q n j + denominator n j + fieldCost n j + size n j + count n j ≤
        P n * R n ^ (B - 1)) ∧
      ∃ Y, valid D n Y ∧
        ∀ j σ, good n j σ → ‖X n j σ - Y j σ‖ ≤ (2 : ℝ) ^ (-(P n * R n ^ D)) := by
  obtain ⟨B,hB,h⟩ := uniformTraceExponent P R q denominator fieldCost size count hp hr hcost
  refine ⟨B,hB,?_⟩
  intro D hD
  filter_upwards [hp,hr,h,models D (by linarith)] with n hn hR hc hm
  exact ⟨hn,hR,hc,hm⟩

/-- Apply the precision choice to the actual two Frobenius sums. Here
the first two terms cover the finite disc budget and the other three
are exactly the logarithms needed by sampleBounds. -/
theorem traceSampleBudgets {I Z : Type*} [Fintype I] [NormedAddCommGroup Z]
    (good : I → Prop) [DecidablePred good] (X Y : I → Z) (dim t : ℕ)
    (P R B D M finiteCost fieldCost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hM : 0 ≤ M) (hx : ∀ j, ‖X j‖ ≤ M)
    (hf : 0 ≤ finiteCost + fieldCost)
    (he : ∀ σ, good σ → ‖X σ - Y σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D)))
    (hcost : finiteCost + fieldCost + Real.logb 2 (1 + (Fintype.card I : ℝ)) +
      Real.logb 2 (1 + Real.sqrt dim) + (t : ℝ) * Real.logb 2 (2 + M) ≤
        P * R ^ (B - 1)) :
    finiteCost + fieldCost ≤ P * R ^ (B - 1) ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      (∀ σ ∈ Finset.univ.filter good, ‖X σ - Y σ‖ ≤ δ) ∧
      (∑ j ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt dim * ‖X j‖ ^ t) ≤ (2 : ℝ) ^ (P * R ^ (B - 1)) ∧
      (∑ j ∈ Finset.univ.filter good, Real.sqrt dim *
        (t * δ * (‖X j‖ + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1)) := by
  have hR : 0 < R := by linarith
  have hsize : Real.logb 2 (1 + (Fintype.card I : ℝ)) +
      Real.logb 2 (1 + Real.sqrt dim) + (t : ℝ) * Real.logb 2 (2 + M) ≤
        P * R ^ (B - 1) := by linarith only [hf,hcost]
  refine ⟨?_, (2 : ℝ) ^ (-(P * R ^ D)), by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity)),
    fun σ hσ => he σ (Finset.mem_filter.mp hσ).2,
    sampleBounds good X dim t P R B D M _ hM hx (by positivity) le_rfl hsize⟩
  have logpos (x : ℝ) (hx1 : 1 ≤ x) : 0 ≤ Real.logb 2 x := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg hx1) (Real.log_nonneg (by norm_num))
  have h₁ : 0 ≤ Real.logb 2 (1 + (Fintype.card I : ℝ)) :=
    logpos _ (le_add_of_nonneg_right (by positivity))
  have h₂ : 0 ≤ Real.logb 2 (1 + Real.sqrt dim) :=
    logpos _ (le_add_of_nonneg_right (by positivity))
  have h₃ : 0 ≤ (t : ℝ) * Real.logb 2 (2 + M) :=
    mul_nonneg (Nat.cast_nonneg _) (logpos _ (by linarith))
  linarith only [hcost,h₁,h₂,h₃]

end Q484.TraceFull

