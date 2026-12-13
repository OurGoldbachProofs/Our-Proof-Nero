import GapsOverlapOrthog
import GapsOverlapTrunc
open Finset
namespace Gaps.Overlap

private theorem sieve_square_bound (I R : Finset ℕ) (B : Finset (Finset ℕ))
    (f : Finset ℕ → ℕ → ℝ) (b : Finset ℕ → ℝ) (X D : ℕ) (prod : ℝ)
    (sub : R ⊆ I) (point : ∀ n ∈ R, ∀ s ∈ B, f s n = b s)
    (orth : ∀ s ∈ B, ∀ t ∈ B,
      ∑ n ∈ I, f s n * f t n ≤ (if s = t then (X:ℝ) * b s else 0) + (D:ℝ)^6)
    (den : 1 ≤ ∑ s ∈ B, b s) (od : 1 ≤ 2 * prod * ∑ s ∈ B, b s) (card : B.card ≤ D) :
    (R.card : ℝ) ≤ 2 * X * prod + (D:ℝ)^8 := by
  have low : (R.card : ℝ) * (∑ s ∈ B, b s)^2 ≤ ∑ n ∈ I, (∑ s ∈ B, f s n)^2 := by
    calc
      _ = ∑ _n ∈ R, (∑ s ∈ B, b s)^2 := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ n ∈ R, (∑ s ∈ B, f s n)^2 :=
        sum_congr rfl fun n hn => congrArg (· ^ 2) (sum_congr rfl (point n hn)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  have high : ∑ n ∈ I, (∑ s ∈ B, f s n)^2 ≤
      (X:ℝ) * (∑ s ∈ B, b s) + (B.card:ℝ)^2 * (D:ℝ)^6 := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ s ∈ B, ∑ t ∈ B, ((if s = t then (X:ℝ) * b s else 0) + (D:ℝ)^6) := by
        refine sum_le_sum fun s hs => ?_
        rw [sum_comm]
        exact sum_le_sum (orth s hs)
      _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        have diag : ∀ s ∈ B, (∑ t ∈ B, if s = t then (X:ℝ) * b s else 0) =
            (X:ℝ) * b s := fun s hs => by simp [hs]
        rw [sum_congr rfl diag, ← Finset.mul_sum]
        ring
  have err : (B.card:ℝ)^2 * (D:ℝ)^6 ≤ (D:ℝ)^8 :=
    calc
      _ ≤ (D:ℝ)^2 * (D:ℝ)^6 := by gcongr
      _ = _ := by ring
  have denpos : 0 < ∑ s ∈ B, b s := by linarith
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos denpos)
  refine (low.trans high).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (err.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ den)))
  linarith only [mul_le_mul_of_nonneg_left od
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) X) denpos.le)]
theorem sift_interval (P A : Finset ℕ) (N X D : ℕ)
    (pr : ∀ p ∈ P, Nat.Prime p)
    (lt : ∀ p ∈ P, (A.image (· % p)).card < p) (hd : 1 < D)
    (mean : ∑ p ∈ P, ((A.image (· % p)).card : ℝ) / p * Real.log p ≤ Real.log D / 2) :
    (((Finset.Ioc N (N+X)).filter fun n => ∀ p ∈ P, ∀ a ∈ A, ¬ p ∣ n+a).card : ℝ) ≤
      2 * X * (∏ p ∈ P, (1 - ((A.image (· % p)).card : ℝ) / p)) + (D:ℝ)^8 := by
  have nonneg : ∀ p ∈ P, 0 ≤ q A p := fun p _ => by unfold q; positivity
  have small : ∀ p ∈ P, q A p < 1 := by
    intro p hp
    exact (div_lt_one (show (0:ℝ) < p by exact_mod_cast (pr p hp).pos)).mpr
      (by exact_mod_cast lt p hp)
  let B := P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D)
  have sub : ∀ s ∈ B, s ⊆ P := fun _ hs => mem_powerset.mp (mem_filter.mp hs).1
  refine sieve_square_bound (Ioc N (N+X)) _ B (term A) (fun s => ∏ p ∈ s, odds A p)
    X D _ (filter_subset _ _) ?_ ?_ ?_ (trunc_odds pr nonneg small hd mean) (trunc_card pr)
  · intro n hn s hs
    exact prod_congr rfl fun p hp => if_neg fun ⟨a,ha,h⟩ =>
      (mem_filter.mp hn).2 p (sub s hs hp) a ha h
  · intro s hs t ht
    exact orthog P A s t N X D pr lt (sub s hs) (sub t ht) (mem_filter.mp hs).2 (mem_filter.mp ht).2
  · have e : (∅ : Finset ℕ) ∈ B := by simp [B, hd.le]
    rw [← show (∏ p ∈ (∅ : Finset ℕ), odds A p) = 1 from prod_empty]
    refine single_le_sum (f := fun s => ∏ p ∈ s, odds A p) ?_ e
    intro s hs
    exact prod_nonneg fun p hp => div_nonneg (nonneg p (sub s hs hp))
      (sub_nonneg.mpr (small p (sub s hs hp)).le)
#print axioms sift_interval
end Gaps.Overlap
