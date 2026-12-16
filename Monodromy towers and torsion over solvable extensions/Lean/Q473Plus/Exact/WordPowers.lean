import Q473Plus.Exact.WordConvolution
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

def positivePart (f : ℕ → A) (n : ℕ) : A := if n = 0 then 0 else f n

noncomputable def logPower (f : ℕ → A) : ℕ → ℕ → A
  | 0 => fun n => if n = 0 then 1 else 0
  | k+1 => orderedConvolution (logPower f k) (positivePart f)

theorem word_power {f : A → A → ℕ → A} (hf : ∀ n, wordSum p n (fun x y => f x y n))
    (k n : ℕ) : wordSum p n (fun x y => logPower (f x y) k n) := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 0
    · subst n
      refine ⟨[⟨[],[],rfl,rfl⟩],fun x y => ?_⟩
      simp [logPower,BlockWord.eval]
    · simpa only [logPower,if_neg h] using (word_zero (p := p) (A := A) n)
  | succ k ih =>
    apply word_convolution (f := fun x y => logPower (f x y) k)
      (g := fun x y => positivePart (f x y)) ih _ n
    intro m
    by_cases h : m = 0
    · simpa only [positivePart,if_pos h] using (word_zero (p := p) (A := A) m)
    · simpa only [positivePart,if_neg h] using hf m

theorem logPower_zero (f : ℕ → A) (k n : ℕ) (lt : n < k) : logPower f k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [logPower,orderedConvolution]
    apply Finset.sum_eq_zero
    intro ij hij
    have e := mem_antidiagonal.mp hij
    by_cases h : ij.2 = 0
    · simp [positivePart,h]
    · rw [ih _ (by omega),zero_mul]

noncomputable def logCoefficient (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    (f : ℕ → A) (n : ℕ) :=
  ∑ k ∈ Icc 1 n, ((-1 : ℚ_[p])^(k+1) / k) • logPower f k n

theorem log_truncate (f : ℕ → A) (n m : ℕ) (h : n ≤ m) :
    logCoefficient p f n = ∑ k ∈ Icc 1 m, ((-1 : ℚ_[p])^(k+1) / k) • logPower f k n := by
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
  intro k hk hn
  rw [logPower_zero f k n (by simp only [mem_Icc] at hk hn; omega),smul_zero]
end Q473Plus.Exact
