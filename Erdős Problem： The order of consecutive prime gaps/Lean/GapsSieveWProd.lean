import GapsSieveCRTProduct
open Finset
namespace Gaps.Sieve

private theorem sum_repeat_primes (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p)
    (f : ℕ → ℕ → ℝ) (a : ℕ) :
    ∑ b ∈ range (a * ∏ p ∈ s, p), ∏ p ∈ s, f p (b % p) =
      (a:ℝ) * ∏ p ∈ s, ∑ x ∈ range p, f p x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    rw [← sum_prod_primes s pr f]
    refine sum_congr rfl fun b _ => prod_congr rfl fun p hp => ?_
    have h : p ∣ a * ∏ q ∈ s, q := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x : ℕ => x) hp) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]

theorem allowed_prod {K W : ℕ} (hW : 0 < W) (H : Fin K → ℕ) :
    (((Finset.range W).filter (fun b => ∀ i, Nat.Coprime (b+H i) W)).card : ℝ) =
      W * ∏ p ∈ W.primeFactors,
        ((((Finset.range p).filter (fun b => ∀ i, ¬ p ∣ b+H i)).card : ℝ)/p) := by
  let f := fun p b : ℕ => if (∀ i, ¬ p ∣ b + H i) then (1:ℝ) else 0
  let D := ∏ p ∈ W.primeFactors, p
  have hd : 0 < D := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have eq : W / D * D = W := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd W)
  have eq' : ((W/D:ℕ):ℝ) * D = W := by exact_mod_cast eq
  have h := sum_repeat_primes W.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    f (W/D)
  rw [eq] at h
  have localSum : ∀ p, (∑ x ∈ range p, f p x) =
      (((range p).filter fun b => ∀ i, ¬ p ∣ b+H i).card : ℝ) := by
    intro p
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [localSum] at h
  have factor (b : ℕ) : (∏ p ∈ W.primeFactors, f p (b%p)) =
      if ∀ i, Nat.Coprime (b + H i) W then (1:ℝ) else 0 := by
    have test (p : ℕ) (i : Fin K) : p ∣ b%p + H i ↔ p ∣ b + H i :=
      ((Nat.mod_modEq b p).add_right (H i)).dvd_iff dvd_rfl
    by_cases good : ∀ i, Nat.Coprime (b + H i) W
    · rw [ite_eq_left good]
      refine prod_eq_one fun p hp => ite_eq_left fun i hi => ?_
      exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
        ((test p i).mp hi) (Nat.dvd_of_mem_primeFactors hp) (good i)
    · rw [ite_eq_right good]
      have bad : ∃ p ∈ W.primeFactors, ¬ ∀ i, ¬ p ∣ b % p + H i := by
        by_contra! no
        exact good fun i => Nat.coprime_of_dvd fun p pp h1 h2 =>
          no p (Nat.mem_primeFactors.mpr ⟨pp,h2,hW.ne'⟩) i ((test p i).mpr h1)
      obtain ⟨p,hp,hb⟩ := bad
      exact prod_eq_zero hp (ite_eq_right hb)
  simp_rw [factor] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  rw [← mul_div_assoc]
  apply (eq_div_iff (by exact_mod_cast hd.ne' : (D:ℝ) ≠ 0)).mpr
  rw [mul_right_comm,eq']

#print axioms allowed_prod
end Gaps.Sieve
