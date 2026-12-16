import Q484.Smooth.WordLocal
import Q484.Local.ReceivingCorrection

namespace Q484.Criterion
open Q484.Smooth Q484.Local

variable {T Ξ I F K : Type*} [Field F] [NormedField K] [Fintype I] [DecidableEq I]

theorem encodedLocal {k : ℕ} (m₀ : ℕ)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : T → ℤ → List Ξ) (Z : Ξ → Matrix I I F)
    (σ : F →+* K) (ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (m₁ m : ℝ) (hm₁ : 0 ≤ m₁) (budget : (k * (3 * 2^k) : ℕ) * m₁ ≤ m)
    (hlen : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (hmem : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₀ l ∧ encode t l = a)
    (hz : ∀ t l, boundedLetter m₀ l → ∀ i j, ‖σ (Z (encode t l) i j)‖ ≤ (2 : ℝ)^m₁) :
    ∀ t u i j, ‖σ (((digits t u).map Z).prod i j)‖ ≤ (2 : ℝ)^m := by
  intro t u i j
  have word (w : List Ξ) (hw : ∀ a ∈ w, ∃ l, boundedLetter m₀ l ∧ encode t l = a) :
      ∀ a b, ‖σ ((w.map Z).prod a b)‖ ≤ (2 : ℝ)^((w.length : ℝ) * m₁) := by
    induction w with
    | nil =>
      intro a b
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      split <;> simp
    | cons c w ih =>
      intro a b
      obtain ⟨l, hl, rfl⟩ := hw c (by simp)
      have ht := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum, List.length_cons,
        Nat.cast_succ, add_mul, one_mul, add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply receiving_sum ultra _ (by positivity)
      intro d
      rw [map_mul, norm_mul]
      exact mul_le_mul (hz t l hl a d) (ht d b) (norm_nonneg _) (by positivity)
  refine (word _ (hmem t u) i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen t u)) hm₁).trans budget

end Q484.Criterion
