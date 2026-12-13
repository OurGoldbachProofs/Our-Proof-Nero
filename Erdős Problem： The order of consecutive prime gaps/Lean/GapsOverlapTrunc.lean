import Mathlib
open Finset
namespace Gaps.Overlap

private theorem log_mass {P : Finset ℕ} {a : ℕ → ℝ}
    (pr : ∀ p ∈ P, Nat.Prime p) (ha : ∀ p ∈ P, 0 ≤ a p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, a p) * Real.log (∏ p ∈ s, p : ℕ)) =
      (∏ p ∈ P, (1 + a p)) * ∑ p ∈ P, a p / (1 + a p) * Real.log p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have pp := (pr p (mem_insert_self _ _)).pos
    have pr' : ∀ r ∈ P, Nat.Prime r := fun r hr => pr r (mem_insert_of_mem hr)
    have ha' : ∀ r ∈ P, 0 ≤ a r := fun r hr => ha r (mem_insert_of_mem hr)
    have step : (∑ s ∈ P.powerset, (∏ r ∈ insert p s, a r) *
        Real.log (∏ r ∈ insert p s, r : ℕ)) =
        a p * Real.log p * (∏ r ∈ P, (1 + a r)) +
        a p * ∑ s ∈ P.powerset, (∏ r ∈ s, a r) * Real.log (∏ r ∈ s, r : ℕ) := by
      rw [prod_one_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      have sub := mem_powerset.mp hs
      have hps : p ∉ s := fun h => hp (sub h)
      have hprod : 0 < ∏ r ∈ s, r := prod_pos fun r hr => (pr' r (sub hr)).pos
      rw [prod_insert hps, prod_insert hps, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
    have hne : 0 < 1 + a p := by linarith [ha p (mem_insert_self p P)]
    rw [sum_powerset_insert hp, step, ih pr' ha', prod_insert hp, sum_insert hp]
    field_simp
    ring

theorem trunc_card {P : Finset ℕ} {D : ℕ} (pr : ∀ p ∈ P, Nat.Prime p) :
    (P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D)).card ≤ D := by
  have subs : ∀ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D), ∀ p ∈ s, Nat.Prime p :=
    fun _ hs p h => pr p (mem_powerset.mp (mem_filter.mp hs).1 h)
  apply le_trans (b := (Ioc 0 D).card) _ (by simp)
  apply Finset.card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p)
  · intro s hs
    exact mem_Ioc.mpr ⟨prod_pos fun p hp => (subs s hs p hp).pos, (mem_filter.mp hs).2⟩
  · intro s hs t ht eq
    exact (Nat.primeFactors_prod (subs s hs)).symm.trans
      ((congrArg Nat.primeFactors eq).trans (Nat.primeFactors_prod (subs t ht)))

theorem trunc_bound {P : Finset ℕ} {a : ℕ → ℝ} {D : ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) (ha : ∀ p ∈ P, 0 ≤ a p) (hd : 1 < D)
    (mean : ∑ p ∈ P, a p / (1+a p) * Real.log p ≤ Real.log D / 2) :
    (∏ p ∈ P, (1+a p)) ≤ 2 * ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D),
      ∏ p ∈ s, a p := by
  have hd' := Real.log_pos (show (1:ℝ) < D by exact_mod_cast hd)
  have cmp : Real.log D * (∏ p ∈ P, (1+a p)) ≤
      Real.log D * (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D), ∏ p ∈ s, a p) +
      ∑ s ∈ P.powerset, (∏ p ∈ s, a p) * Real.log (∏ p ∈ s, p : ℕ) := by
    rw [prod_one_add, sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hw := prod_nonneg (s := s) (f := a) fun p hp => ha p (mem_powerset.mp hs hp)
    have hp : 0 < ∏ p ∈ s, p := prod_pos fun p h => (pr p (mem_powerset.mp hs h)).pos
    split
    · exact le_add_of_nonneg_right (mul_nonneg hw (Real.log_nonneg (by exact_mod_cast hp)))
    · next h =>
      rw [mul_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by exact_mod_cast (le_of_not_ge h))) hw
  rw [log_mass pr ha] at cmp
  have pos : 0 ≤ ∏ p ∈ P, (1 + a p) := prod_nonneg fun p h => by linarith [ha p h]
  apply le_of_mul_le_mul_left _ hd'
  linarith only [cmp, mul_le_mul_of_nonneg_left mean pos]

theorem trunc_odds {P : Finset ℕ} {q : ℕ → ℝ} {D : ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ P, 0 ≤ q p) (lt : ∀ p ∈ P, q p < 1)
    (hd : 1 < D) (mean : ∑ p ∈ P, q p * Real.log p ≤ Real.log D / 2) :
    1 ≤ 2 * (∏ p ∈ P, (1 - q p)) * ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D),
      ∏ p ∈ s, q p / (1 - q p) := by
  have pos : ∀ p ∈ P, 0 < 1 - q p := fun p h => sub_pos.mpr (lt p h)
  have odds : ∀ p ∈ P, 1 + q p / (1-q p) = 1 / (1-q p) := by
    intro p hp
    have := pos p hp
    field_simp
    ring
  have h := trunc_bound (a := fun p => q p / (1 - q p)) pr
    (fun p h => div_nonneg (hq p h) (pos p h).le) hd (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mean
      intro p hp
      have := pos p hp
      rw [odds p hp]
      field_simp)
  have he : (∏ p ∈ P, (1 - q p)) * (∏ p ∈ P, (1 + q p / (1 - q p))) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    rw [odds p hp, mul_one_div, div_self (pos p hp).ne']
  convert mul_le_mul_of_nonneg_left h (prod_nonneg fun p hp => (pos p hp).le) using 1
  · exact he.symm
  · ring

#print axioms trunc_card
#print axioms trunc_odds
end Gaps.Overlap
