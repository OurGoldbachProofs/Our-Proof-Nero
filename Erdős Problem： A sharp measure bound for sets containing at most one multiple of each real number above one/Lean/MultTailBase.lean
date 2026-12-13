import Mathlib
namespace Multiples
open Finset
noncomputable def tailFrac (n h : ℕ) : ℝ := 2*h/(2*(n:ℝ)-h-1)

private lemma sum_real_range (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ range n, (i:ℝ)) * 2 = n * ((n:ℝ)-1) := by
  have H := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two n)
  push_cast [Nat.cast_sub hn] at H
  exact H

lemma tail_sum {n h : ℕ} (hh : 0 < h) (hn : h < n) :
    tailFrac n h ≤ ∑ m ∈ Ico (n-h) n, 1/(m:ℝ) := by
  have eq : (∑ i ∈ Ico (n-h) n, (i:ℝ)) * 2 = h * (2*(n:ℝ)-h-1) := by
    rw [sum_Ico_eq_sub _ (by omega), sub_mul, sum_real_range n (by omega),
      sum_real_range (n-h) (by omega), Nat.cast_sub hn.le]
    ring
  have cnt : #(Ico (n-h) n) = h := by rw [Nat.card_Ico]; omega
  have pos : 0 < (h:ℝ) := by exact_mod_cast hh
  have lt : (h:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (Ico (n-h) n)
    (f := fun i => (i:ℝ)) (g := fun i => 1/(i:ℝ)) (r := fun _ => (1:ℝ))
    (by intros; positivity) (by intros; positivity) (by
      intro i hi
      have ii : i ≠ 0 := by have := mem_Ico.mp hi; omega
      simp [ii])
  rw [sum_const,cnt,nsmul_eq_mul,mul_one] at cs
  apply (div_le_iff₀ (show 0 < 2*(n:ℝ)-h-1 by linarith)).mpr
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [cs, congrArg (fun x => x * (∑ i ∈ Ico (n-h) n, 1/(i:ℝ))) eq]

lemma tail_num {n : ℕ} (hn : 8 ≤ n) :
    1 + 1/500 ≤ tailFrac n (n/2) + 17/40*tailFrac n (2*n/5) + 23/40*tailFrac n (n/3) := by
  by_cases small : n < 12
  · interval_cases n <;> norm_num [tailFrac]
  have bound (h : ℕ) (hh : h < n) : 0 < 2*(n:ℝ)-h-1 := by
    have a : (8:ℝ) ≤ n := by exact_mod_cast hn
    have b : (h:ℝ) < n := by exact_mod_cast hh
    linarith
  have a : 22/35 ≤ tailFrac n (n/2) := by
    apply (le_div_iff₀ (bound _ (show n/2 < n by omega))).mpr
    have : 44*n ≤ 92*(n/2)+22 := by omega
    linarith [show (44:ℝ)*n ≤ 92*((n/2:ℕ):ℝ)+22 by exact_mod_cast this]
  have b : 8/19 ≤ tailFrac n (2*n/5) := by
    apply (le_div_iff₀ (bound _ (show 2*n/5 < n by omega))).mpr
    have : 16*n ≤ 46*(2*n/5)+8 := by omega
    linarith [show (16:ℝ)*n ≤ 46*((2*n/5:ℕ):ℝ)+8 by exact_mod_cast this]
  have c : 20/59 ≤ tailFrac n (n/3) := by
    apply (le_div_iff₀ (bound _ (show n/3 < n by omega))).mpr
    have : 40*n ≤ 138*(n/3)+20 := by omega
    linarith [show (40:ℝ)*n ≤ 138*((n/3:ℕ):ℝ)+20 by exact_mod_cast this]
  linarith
#print axioms tail_num
end Multiples
