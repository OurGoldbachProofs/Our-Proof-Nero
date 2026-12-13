import Mathlib
open Finset
namespace Gaps.Sieve

private theorem valuation_step {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : p ∣ n) :
    (p : ℝ) * ((n.factorization p : ℝ) / n) =
    ((n / p : ℕ) : ℝ)⁻¹ + (((n / p).factorization p : ℝ) / ((n / p : ℕ) : ℝ)) := by
  obtain ⟨m,rfl⟩ := h
  have hm := right_ne_zero_of_mul hn
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.factorization_mul hp.ne_zero hm,
    Finsupp.add_apply, hp.factorization_self]
  push_cast
  field_simp
  <;> ring

private theorem valuation_sum {p : ℕ} (hp : p.Prime) (t : Finset ℕ)
    (pos : ∀ n ∈ t, n ≠ 0) (closed : ∀ n ∈ t, p ∣ n → n / p ∈ t) :
    (∑ n ∈ t, (n.factorization p : ℝ) / n) ≤
      (∑ n ∈ t, (n : ℝ)⁻¹) / (p - 1 : ℝ) := by
  have h : (p : ℝ) * (∑ n ∈ t, (n.factorization p : ℝ) / n) ≤
      ∑ n ∈ t, ((n : ℝ)⁻¹ + (n.factorization p : ℝ) / n) := by
    rw [Finset.mul_sum]
    have hf : ∀ n ∈ t, (p : ℝ) * ((n.factorization p : ℝ) / n) ≠ 0 → p ∣ n := by
      intro n _ h
      by_contra he
      exact h (by simp [Nat.factorization_eq_zero_of_not_dvd he])
    rw [← Finset.sum_filter_of_ne hf]
    apply Finset.sum_le_sum_of_injOn (fun n => n / p)
    · intro a ha b hb he
      exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
        ((congrArg (· * p) he).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
    · intro n hn
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
      exact closed a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    · intro n hn
      exact (valuation_step hp (pos n (mem_filter.mp hn).1) (mem_filter.mp hn).2).le
    · intros; positivity
  rw [Finset.sum_add_distrib] at h
  have gt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  apply (le_div_iff₀ (sub_pos.mpr gt)).mpr
  linarith

private theorem split_log {n D : ℕ} (hn : n ≠ 0) (sub : n.primeFactors ⊆ D.primeFactors) :
    Real.log n / n =
      ∑ p ∈ D.primeFactors, ((n.factorization p : ℝ) / n) * Real.log p := by
  have prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  have lg := congrArg Real.log prod
  rw [Real.log_prod (fun p h => pow_ne_zero _ (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors h).ne_zero))] at lg
  rw [lg, Finset.sum_div]
  refine (sum_congr rfl (fun p _ => ?_)).trans (sum_subset sub ?_)
  · rw [Real.log_pow]; ring
  · intro p hp h
    have nd : ¬ p ∣ n := fun hd => h (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,hd,hn⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd]

theorem smooth_log_bound {D : ℕ} {H : ℝ} (s : Finset ℕ)
    (mass : HasSum (fun n : ℕ => if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors
      then (n : ℝ)⁻¹ else 0) H) :
    (∑ n ∈ s, if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors then Real.log n / n else 0) ≤
      H * ∑ p ∈ D.primeFactors, Real.log p / (p - 1 : ℝ) := by
  let t := (range (s.sup id + 1)).filter (fun n => n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors)
  have ht : ∀ n ∈ t, n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors :=
    fun _ hn => (mem_filter.mp hn).2
  have bound : (∑ n ∈ t, (n : ℝ)⁻¹) ≤ H := by
    refine le_trans ?_ (sum_le_hasSum t (fun n _ => by split <;> positivity) mass)
    exact sum_le_sum fun n hn => by rw [if_pos (ht n hn)]
  rw [← sum_filter]
  apply le_trans (b := ∑ n ∈ t, Real.log n / n)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨h,hn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h)),hn⟩
    · exact fun n _ _ => div_nonneg (Real.log_natCast_nonneg n) (by positivity)
  rw [sum_congr rfl (fun n hn => split_log (ht n hn).1 (ht n hn).2),sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have closed : ∀ n ∈ t, p ∣ n → n / p ∈ t := by
    intro n hn hd
    have pos := (ht n hn).1
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self n p)
      (mem_range.mp (mem_filter.mp hn).1)),
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero pos) hd) prime.pos).ne',
      (Nat.primeFactors_mono ⟨p,(Nat.div_mul_cancel hd).symm⟩ pos).trans (ht n hn).2⟩
  rw [← Finset.sum_mul]
  have gt : (1 : ℝ) < p := by exact_mod_cast prime.one_lt
  refine (mul_le_mul_of_nonneg_right
    ((valuation_sum prime t (fun n hn => (ht n hn).1) closed).trans
      (div_le_div_of_nonneg_right bound (sub_nonneg.mpr gt.le))) (Real.log_natCast_nonneg p)).trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
#print axioms smooth_log_bound
end Gaps.Sieve
