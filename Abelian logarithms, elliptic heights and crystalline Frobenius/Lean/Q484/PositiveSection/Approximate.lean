import Q484.Arch.Section

namespace Q484.PositiveSection

/-- The numerical consequences of the construction on FW p.84, before
division. Sections are evaluated in unit frames, chosen pointwise. -/
theorem approximate {X S : Type*} (eval : S → X → ℂ) (h f cut v : X → ℂ)
    (M g : ℕ) {η D V U G A B C K : ℝ}
    (hη : 0 < η) (hsmall : 2 * η ≤ 1) (hM : 1 ≤ (M : ℝ))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (hD : 0 ≤ D) (hk : 0 < K)
    (hd : D ≤ A * η⁻¹ * (2 * η) ^ M * G)
    (hs : V ≤ (Real.sqrt (K * M))⁻¹ * D)
    (hm : ∀ x, 4 * η ≤ ‖h x‖ → ‖v x‖ ≤ C * (M : ℝ) ^ g * V)
    (hu : U ≤ B * G)
    (hcut : ∀ x, 2 * η ≤ ‖h x‖ → cut x = 1)
    (halg : ∃ s : S, (∀ x, eval s x = cut x * f x * h x ^ M - v x) ∧
      ∀ x, ‖eval s x‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∃ s : S, (∀ x, 4 * η ≤ ‖h x‖ →
      ‖eval s x / h x ^ M - f x‖ ≤
        (C * (Real.sqrt K)⁻¹ * A * (M : ℝ) ^ g * η⁻¹ * G) * (1/2 : ℝ)^M) ∧
      ∀ x, ‖eval s x‖ ≤ C * (M : ℝ)^g * ((B + (Real.sqrt K)⁻¹ * A * η⁻¹) * G) := by
  obtain ⟨s, he, hsup⟩ := halg
  have hv : V ≤ (Real.sqrt K)⁻¹ * D := by
    apply hs.trans
    rw [← one_div, ← one_div (Real.sqrt K)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
      (Real.sqrt_pos.2 hk) (Real.sqrt_le_sqrt (le_mul_of_one_le_right hk.le hM))
      ) hD
  refine ⟨s, ?_, fun x => (hsup x).trans ?_⟩
  · intro x hx
    rw [he, hcut x (by linarith), one_mul]
    exact Q484.Arch.section_local_error _ _ _ M g hη hx (by positivity) hc hd hv (hm x hx)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul, mul_assoc (Real.sqrt K)⁻¹ A, mul_assoc (Real.sqrt K)⁻¹]
    refine add_le_add hu (hv.trans (mul_le_mul_of_nonneg_left (hd.trans ?_) (by positivity)))
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall)) hg

end Q484.PositiveSection

