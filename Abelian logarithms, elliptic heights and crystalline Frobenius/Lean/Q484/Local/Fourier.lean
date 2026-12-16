import Mathlib

namespace Q484.Local

/- Q484_Heights_Frobenius.tex, lines 868–880. Enlarge the frequency cutoff
so C q / (η Lcut) ≤ 1/8. The cost B includes H and the constant part
of the counting and jet losses, while D is J+d. -/
lemma fourier_shell_decay (q B D h : ℕ) (hB : B ≤ q) (hD : D < q)
    {r : ℝ} (hr : 0 ≤ r) (hcut : r ≤ 1 / 2 ^ (3 + h)) :
    (2 : ℝ) ^ (B + h * D) * r ^ q ≤
      (1 / 2 : ℝ) ^ (q + 1) * (1 / 2 : ℝ) ^ h := by
  have hexp : B + h * D + (q + 1 + h) ≤ (3 + h) * q := by
    have hh := Nat.mul_le_mul_left h (show D + 1 ≤ q from hD)
    rw [Nat.mul_add, Nat.mul_one] at hh
    rw [Nat.add_mul]
    omega
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hcut q)
    (by positivity : (0 : ℝ) ≤ 2 ^ (B + h * D))).trans ?_
  rw [← pow_add, div_pow, one_pow, ← pow_mul, div_pow, one_pow,
    ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hexp

/-- Each shell is a finite set of frequencies. The hypothesis on its cost
bounds the sum of the jet weights on the shell. -/
lemma fourier_shell_bound {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (q B D h : ℕ) (hB : B ≤ q) (hD : D < q)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∑ i ∈ s, w i ≤ (2 : ℝ) ^ (B + h * D))
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1 / 2 ^ (3 + h)) :
    ∑ i ∈ s, w i * r i ^ q ≤
      (1 / 2 : ℝ) ^ (q + 1) * (1 / 2 : ℝ) ^ h := by
  calc
    _ ≤ ∑ i ∈ s, w i * (1 / (2 : ℝ) ^ (3 + h)) ^ q :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hr i hi).1 (hr i hi).2 q) (hw i hi)
    _ ≤ (2 : ℝ) ^ (B + h * D) * (1 / (2 : ℝ) ^ (3 + h)) ^ q := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := fourier_shell_decay q B D h hB hD (by positivity) le_rfl

lemma fourier_dyadic_tail (q : ℕ) (a : ℕ → ℝ) (ha : ∀ h, 0 ≤ a h)
    (hb : ∀ h, a h ≤ (1 / 2 : ℝ) ^ (q + 1) * (1 / 2 : ℝ) ^ h) :
    Summable a ∧ ∑' h, a h ≤ (1 / 2 : ℝ) ^ q := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ (q + 1))
  have ht := Summable.of_nonneg_of_le ha hb hs.summable
  refine ⟨ht, (ht.tsum_le_tsum hb hs.summable).trans ?_⟩
  rw [hs.tsum_eq, pow_succ]
  norm_num
  <;> linarith

end Q484.Local
