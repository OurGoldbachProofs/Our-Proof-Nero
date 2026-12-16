import Q484.Signed.CMMarkCoordinateBounds

namespace Q484.Signed
open Q484.HeightGrid NumberField

noncomputable section
variable {F K : Type} [NormedField F] [NormedField K]
    [IsUltrametricDist K] {base : ℕ} {x y b : ℕ → F} {g₂ : F}

def cmMarkHRate (x : ℕ → F) (b : F) : ℕ → F
  | 0 => -b
  | i+1 => -x i

def cmMarkHExp (x : ℕ → F) (b : F) : ℕ → F
  | 0 => 1
  | n+1 => ∑ i ∈ Finset.range (n+1),
      (n.choose i : F) * (cmMarkHRate x b i * cmMarkHExp x b (n-i))
termination_by n => n
decreasing_by omega

@[simp] theorem cmMarkHExp_zero (x : ℕ → F) (b : F) : cmMarkHExp x b 0 = 1 := by
  rw [cmMarkHExp]

theorem cmMarkHExp_succ (x : ℕ → F) (b : F) (n : ℕ) :
    cmMarkHExp x b (n+1) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : F) * (cmMarkHRate x b i * cmMarkHExp x b (n-i)) := by
  rw [cmMarkHExp]

variable [NumberField F]

theorem cm_mark_h_exp_bounds (σ : F →+* K) (jet : HJet x y b g₂)
    (hx : ∃ z : 𝓞 F, (base : F) * x 0 = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (base : F)^2 * y 0 = algebraMap (𝓞 F) F z)
    (hb : ∃ z : 𝓞 F, (base : F) * b 0 = algebraMap (𝓞 F) F z)
    (hg : ∃ z : 𝓞 F, (base : F)^3 * g₂ / 2 = algebraMap (𝓞 F) F z)
    {A : ℝ} (hA : 1 ≤ A)
    (hx' : ‖σ (x 0)‖ ≤ A) (hy' : ‖σ (y 0)‖ ≤ A^2) (hb' : ‖σ (b 0)‖ ≤ A)
    (hg' : ‖σ g₂ / 2‖ ≤ A^3) (n : ℕ) :
    (∃ z : 𝓞 F, ((base^n : ℕ) : F) * cmMarkHExp x (b 0) n = algebraMap (𝓞 F) F z) ∧
    ‖σ (cmMarkHExp x (b 0) n)‖ ≤ A^n := by
  have ha := zero_le_one.trans hA
  have rate (i : ℕ) :
      (∃ z : 𝓞 F, (base : F)^(i+1) * cmMarkHRate x (b 0) i = algebraMap (𝓞 F) F z) ∧
      ‖σ (cmMarkHRate x (b 0) i)‖ ≤ A^(i+1) := by
    cases i with
    | zero =>
      obtain ⟨a,ha₀⟩ := hb
      refine ⟨⟨-a, ?_⟩, ?_⟩
      · simp only [Nat.zero_add, cmMarkHRate, pow_one, mul_neg, ha₀, map_neg]
      · simpa only [Nat.zero_add, cmMarkHRate, map_neg, norm_neg, pow_one] using hb'
    | succ i =>
      obtain ⟨a,ha₀⟩ := (cm_mark_h_integral jet hx hy hb hg i).1
      have hn := ((cm_mark_h_embedded σ jet).bound hA hx' hy' hb' hg' i).1
      refine ⟨⟨-((base : 𝓞 F) * a), ?_⟩, ?_⟩
      · rw [cmMarkHRate, mul_neg, map_neg, map_mul, map_natCast, ← ha₀, pow_succ' _ (i+1),
          mul_assoc]
      · rw [cmMarkHRate, map_neg, norm_neg]
        exact hn.trans (pow_le_pow_right₀ hA (by omega))
  simp only [Nat.cast_pow]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨⟨1, by simp⟩, by simp⟩
    | succ n =>
      rw [cmMarkHExp_succ]
      constructor
      · have hs (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
            ∃ z : 𝓞 F, (base : F)^(n+1) *
              ((n.choose i : F) * (cmMarkHRate x (b 0) i * cmMarkHExp x (b 0) (n-i))) =
              algebraMap (𝓞 F) F z := by
          have hi' := Finset.mem_range.mp hi
          obtain ⟨a,ha₀⟩ := (rate i).1
          obtain ⟨c,hc⟩ := (ih (n-i) (by omega)).1
          refine ⟨(n.choose i : 𝓞 F) * (a * c), ?_⟩
          simp only [map_mul, map_natCast, ← ha₀, ← hc]
          rw [show n+1 = (i+1) + (n-i) by omega, pow_add]
          ring
        choose! z hz using hs
        refine ⟨∑ i ∈ Finset.range (n+1), z i, ?_⟩
        rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl hz]
      · rw [map_sum]
        apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [map_mul, map_natCast, norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K _)).trans
        rw [map_mul, norm_mul]
        apply (mul_le_mul (rate i).2 (ih (n-i) (by omega)).2
          (norm_nonneg _) (by positivity)).trans
        rw [← pow_add, show i+1+(n-i) = n+1 by omega]

end
end Q484.Signed

