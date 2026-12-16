import Mathlib

namespace Q484.Tubes

theorem atlasDecay {ι : Type*} (s : Finset ι) (C B L D u : ι → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hL : ∀ i ∈ s, 0 ≤ L i) (hD : ∀ i ∈ s, 0 ≤ D i)
    (hu : ∀ i ∈ s, 0 < u i) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ R N η : ℝ, 1 ≤ R →
      η = (R ^ c)⁻¹ → 0 ≤ N → 1 / N ≤ η →
      (∑ i ∈ s, C i * (B i * (η + L i * (1 / N + D i * η))) ^ (2 / u i)) ≤
        K * (R ^ A)⁻¹ := by
  classical
  let c := 1 + ∑ i ∈ s, A * u i / 2
  have hterm : ∀ i ∈ s, 0 ≤ A * u i / 2 := by
    intro i hi
    have := hu i hi
    positivity
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg hterm)
  refine ⟨c, ∑ i ∈ s, C i * (B i * (1 + L i * (1 + D i))) ^ (2 / u i),
    hc, Finset.sum_nonneg ?_, ?_⟩
  · intro i hi
    have h₁ := hC i hi
    have h₂ := hB i hi
    have h₃ := hL i hi
    have h₄ := hD i hi
    positivity
  intro R N η hR hη hN hNη
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hη₀ : 0 ≤ η := by rw [hη]; positivity
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h₁ := hC i hi
  have h₂ := hB i hi
  have h₃ := hL i hi
  have h₄ := hD i hi
  have h₅ := hu i hi
  have hci : A * u i / 2 ≤ c := by
    unfold c
    exact (Finset.single_le_sum hterm hi).trans (le_add_of_nonneg_left zero_le_one)
  have hpow : η ^ (2 / u i) ≤ (R ^ A)⁻¹ := by
    rw [hη, ← Real.rpow_neg hR₀, ← Real.rpow_mul hR₀, ← Real.rpow_neg hR₀]
    apply Real.rpow_le_rpow_of_exponent_le hR
    rw [neg_mul, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ h₅]
    linarith
  have hb : B i * (η + L i * (1 / N + D i * η)) ≤
      B i * (1 + L i * (1 + D i)) * η := by
    calc
      _ ≤ B i * (η + L i * (η + D i * η)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (add_le_add hNη le_rfl) h₃)) h₂
      _ = _ := by ring
  rw [mul_assoc (C i)]
  apply mul_le_mul_of_nonneg_left _ h₁
  refine (Real.rpow_le_rpow (by positivity) hb (by positivity : 0 ≤ 2 / u i)).trans ?_
  rw [Real.mul_rpow (by positivity) hη₀]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end Q484.Tubes
