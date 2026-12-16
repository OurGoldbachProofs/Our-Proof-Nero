import Mathlib

namespace Q484.Signed
open NumberField

variable {F K : Type} [Field F]

noncomputable def cmMarkMixed (b : ℕ → F) (k n : ℕ) : F :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | n+1 => ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (k+1),
      (n.choose i : F) * (k.choose j : F) * (-b (i+j)) * cmMarkMixed b (k-j) (n-i)
termination_by n
decreasing_by omega

@[simp] theorem cmMarkMixed_zero (b : ℕ → F) (k : ℕ) :
    cmMarkMixed b k 0 = if k = 0 then 1 else 0 := by
  rw [cmMarkMixed]

theorem cmMarkMixed_succ (b : ℕ → F) (k n : ℕ) :
    cmMarkMixed b k (n+1) = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (k+1),
      (n.choose i : F) * (k.choose j : F) * (-b (i+j)) * cmMarkMixed b (k-j) (n-i) := by
  rw [cmMarkMixed]

variable [NumberField F] [NormedField K] [IsUltrametricDist K]

private theorem cm_mixed_sum (σ : F →+* K) (m : ℕ) (f : ℕ → F) (D : F) (C : ℝ)
    (hc : 0 ≤ C)
    (h : ∀ i ∈ Finset.range m, (∃ z : 𝓞 F, D*f i = algebraMap (𝓞 F) F z) ∧ ‖σ (f i)‖ ≤ C) :
    (∃ z : 𝓞 F, D * (∑ i ∈ Finset.range m, f i) = algebraMap (𝓞 F) F z) ∧
      ‖σ (∑ i ∈ Finset.range m, f i)‖ ≤ C := by
  constructor
  · choose! z hz using fun i hi => (h i hi).1
    refine ⟨∑ i ∈ Finset.range m, z i, ?_⟩
    rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl hz]
  · rw [map_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc
    exact fun i hi => (h i hi).2

theorem cm_mark_mixed_bounds (σ : F →+* K) (b : ℕ → F) {base : ℕ} {A : ℝ}
    (hd : ∀ j, ∃ z : 𝓞 F, ((base^(j+1) : ℕ) : F)*b j = algebraMap (𝓞 F) F z)
    (hA : 0 ≤ A) (hb : ∀ j, ‖σ (b j)‖ ≤ A^(j+1)) (k n : ℕ) :
    (∃ z : 𝓞 F, ((base^(k+n) : ℕ) : F)*cmMarkMixed b k n = algebraMap (𝓞 F) F z) ∧
      ‖σ (cmMarkMixed b k n)‖ ≤ A^(k+n) := by
  simp only [Nat.cast_pow] at hd ⊢
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      by_cases hk : k = 0
      · subst k
        exact ⟨⟨1, by simp⟩, by simp⟩
      · refine ⟨⟨0, by simp [hk]⟩, ?_⟩
        simpa [hk] using pow_nonneg hA k
    | succ n =>
      rw [cmMarkMixed_succ]
      refine cm_mixed_sum σ _ _ _ _ (by positivity) ?_
      intro i hi
      refine cm_mixed_sum σ _ _ _ _ (by positivity) ?_
      intro j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have ht : k+(n+1) = (i+j+1) + (k-j+(n-i)) := by omega
      obtain ⟨⟨c,hc⟩,hn⟩ := ih (n-i) (by omega) (k-j)
      obtain ⟨a,ha⟩ := hd (i+j)
      constructor
      · refine ⟨(n.choose i : 𝓞 F) * (k.choose j : 𝓞 F) * (-a) * c, ?_⟩
        simp only [map_mul, map_neg, map_natCast, ← ha, ← hc]
        rw [ht, pow_add]
        ring
      · simp only [map_mul, map_neg, map_natCast, norm_mul, norm_neg]
        have hm : ‖(n.choose i : K)‖ * ‖(k.choose j : K)‖ ≤ 1 :=
          mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one K _) (norm_nonneg _)
            (IsUltrametricDist.norm_natCast_le_one K _)
        rw [ht, pow_add]
        exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hm).trans (hb (i+j)))
          hn (norm_nonneg _) (by positivity)

end Q484.Signed
