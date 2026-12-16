import Q484.Local.WeightedLetterIdentity

namespace Q484.Local
open Q484.Readout MvPolynomial
open scoped Classical
attribute [local instance] Q484.Readout.jetAntidiagonal

variable {F L I : Type} [Field F] [NormedField L] {d : ℕ}

private theorem weightedUltraSum {T : Type} (σ : F →+* L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset T) (f : T → F) {w R : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ R)
    (h : ∀ i ∈ s, ‖σ (f i)‖ * w ≤ R) :
    ‖σ (∑ i ∈ s, f i)‖ * w ≤ R := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, map_add]
    refine (mul_le_mul_of_nonneg_right (ultra _ _) hw).trans ?_
    rw [max_mul_of_nonneg _ _ hw]
    exact max_le (h i (by simp)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem discLetterMul (σ : F →+* L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {δ A B : ℝ} (hd : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : (Fin d → ℕ) → F}
    (ha : ∀ k, ‖σ (a k)‖ * δ^(∑ i, k i) ≤ A)
    (hb : ∀ k, ‖σ (b k)‖ * δ^(∑ i, k i) ≤ B) (k : Fin d → ℕ) :
    ‖σ (jetConvolution a b k)‖ * δ^(∑ i, k i) ≤ A * B := by
  unfold jetConvolution
  refine weightedUltraSum σ ultra _ _ (pow_nonneg hd _) (mul_nonneg hA hB) ?_
  intro ij hij
  rw [map_mul, norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  simp only [Pi.add_apply, Finset.sum_add_distrib, pow_add]
  rw [mul_mul_mul_comm]
  exact mul_le_mul (ha ij.1) (hb ij.2) (by positivity) hA

set_option maxHeartbeats 1500000 in
theorem discLetterGauss (σ : F →+* L) (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (q : MvPolynomial I F) (B : I → (Fin d → ℕ) → F)
    {δ H M : ℝ} (hd : 0 ≤ δ) (hH : 1 ≤ H)
    (hB : ∀ u k, ‖σ (B u k)‖ * δ^(∑ i, k i) ≤ H)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M) (k : Fin d → ℕ) :
    ‖σ (letterCoeff q B k)‖ * δ^(∑ i, k i) ≤ M * H^q.totalDegree := by
  have hh := zero_le_one.trans hH
  have hm := (norm_nonneg _).trans (hq 0)
  have one (j : Fin d → ℕ) : ‖σ (if j = 0 then 1 else 0)‖ * δ^(∑ i, j i) ≤ 1 := by
    by_cases hj : j = 0 <;> simp [hj]
  have hp (u : I) (n : ℕ) : ∀ j, ‖σ (letterPower (B u) n j)‖ * δ^(∑ i, j i) ≤ H^n := by
    induction n with
    | zero => rw [pow_zero]; exact one
    | succ n ih =>
      rw [pow_succ]
      exact discLetterMul σ ultra hd (pow_nonneg hh n) hh ih (hB u)
  have ht (m : I →₀ ℕ) (l : List I) : ∀ j,
      ‖σ (letterProduct B m l j)‖ * δ^(∑ i, j i) ≤ H^(l.map (fun u => m u)).sum := by
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, pow_zero]; exact one
    | cons u l ih =>
      rw [List.map_cons, List.sum_cons, pow_add]
      exact discLetterMul σ ultra hd (pow_nonneg hh _) (pow_nonneg hh _) (hp u (m u)) ih
  unfold letterCoeff
  refine weightedUltraSum σ ultra _ _ (pow_nonneg hd _) (mul_nonneg hm (pow_nonneg hh _)) ?_
  intro m hmem
  have hb : ‖σ (letterProduct B m m.support.toList k)‖ * δ^(∑ i, k i) ≤
      H^(∑ u ∈ m.support, m u) := by
    simpa using ht m m.support.toList k
  rw [map_mul, norm_mul, mul_assoc]
  exact mul_le_mul (hq m) (hb.trans (pow_le_pow_right₀ hH (le_totalDegree hmem)))
    (by positivity) hm

end Q484.Local
