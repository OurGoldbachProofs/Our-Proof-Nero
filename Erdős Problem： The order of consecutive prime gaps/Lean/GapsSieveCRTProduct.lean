import Mathlib

open Finset

namespace Gaps.Sieve

theorem sum_mul_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (f g : ℕ → ℝ) :
    ∑ n ∈ range (a*b), f (n%a)*g (n%b) =
      (∑ i ∈ range a, f i)*(∑ j ∈ range b, g j) := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij (fun n _ => (n % a, n % b)) ?_ ?_ ?_ (by intros; rfl)
  · exact fun n _ => mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt n ha), mem_range.mpr (Nat.mod_lt n hb)⟩
  · intro x hx y hy h
    have e : x % (a*b) = y % (a*b) :=
      (Nat.modEq_and_modEq_iff_modEq_mul cop).mp (Prod.mk.inj h)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at e
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    refine ⟨(Nat.chineseRemainder cop x y).val,
      mem_range.mpr (Nat.chineseRemainder_lt_mul cop x y ha.ne' hb.ne'), Prod.ext ?_ ?_⟩
    · exact Eq.trans (Nat.chineseRemainder cop x y).property.1
        (Nat.mod_eq_of_lt (mem_range.mp hx))
    · exact Eq.trans (Nat.chineseRemainder cop x y).property.2
        (Nat.mod_eq_of_lt (mem_range.mp hy))

theorem sum_prod_primes (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℕ → ℝ) :
    ∑ r ∈ range (∏ p ∈ s, p), ∏ p ∈ s, f p (r % p) =
      ∏ p ∈ s, ∑ x ∈ range p, f p x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have pp := pr p (mem_insert_self p s)
    have ps : ∀ i ∈ s, Nat.Prime i := fun i hi => pr i (mem_insert_of_mem hi)
    have pos : 0 < ∏ i ∈ s, i := prod_pos fun i hi => (ps i hi).pos
    have cop : p.Coprime (∏ i ∈ s, i) :=
      Nat.coprime_prod_right_iff.mpr fun i hi =>
        (Nat.coprime_primes pp (ps i hi)).mpr (fun e => hp (e.symm ▸ hi))
    simp only [prod_insert hp]
    rw [← ih ps, ← sum_mul_mod pp.pos pos cop]
    refine sum_congr rfl fun r _ => congrArg (fun x : ℝ => f p (r%p)*x) ?_
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.mod_mod_of_dvd r (dvd_prod_of_mem (fun x : ℕ => x) hi)]

theorem sum_prod_primeFactors {q : ℕ} (hq : 0 < q) (sq : Squarefree q) (f : ℕ → ℕ → ℝ) :
    ∑ r ∈ range q, ∏ p ∈ q.primeFactors, f p (r % p) =
      ∏ p ∈ q.primeFactors, ∑ x ∈ range p, f p x := by
  have h := sum_prod_primes q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) f
  rwa [Nat.prod_primeFactors_of_squarefree sq] at h

theorem prod_primeFactors_denominator {q : ℕ} (sq : Squarefree q) (primeShift : Option ℕ) :
    (∏ p ∈ q.primeFactors, (if primeShift.isSome then (p:ℝ)-1 else p)) =
      if primeShift.isSome then (q.totient:ℝ) else q := by
  cases primeShift with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq]
  | some h =>
    simp only [Option.isSome_some, if_true]
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul, Nat.cast_prod]
    exact prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

#print axioms sum_prod_primeFactors
#print axioms prod_primeFactors_denominator
end Gaps.Sieve
