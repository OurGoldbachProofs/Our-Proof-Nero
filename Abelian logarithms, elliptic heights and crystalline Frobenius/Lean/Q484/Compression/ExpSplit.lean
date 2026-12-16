import Q484.Compression.PhaseSub

noncomputable section
namespace Q484.Compression
open MvPolynomial

def expWeight (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹

private theorem expWeight_choose {n i : ℕ} (h : i ≤ n) :
    expWeight n * n.choose i = expWeight i * expWeight (n-i) := by
  have hh : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : ((n-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  unfold expWeight
  field_simp
  exact hh

private theorem expTriangle (K : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.range K, ∑ i ∈ Finset.range (n+1), f i (n-i)) =
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (K-i), f i j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun i =>
      ∑ j ∈ Finset.range (K+1-i), f i j), Finset.sum_range_succ (f := fun i => f i (K-i))]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show K+1-i = K-i+1 by omega, Finset.sum_range_succ]
    · simp

variable {σ : Type*}

theorem pow_coeff_zero_below (P : MvPolynomial σ ℂ) (hp : P.coeff 0 = 0)
    (n : ℕ) (d : σ →₀ ℕ) (hd : d.degree < n) : (P ^ n).coeff d = 0 := by
  classical
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have he : a.1 + a.2 = d := by simpa using ha
    rw [← he, map_add] at hd
    by_cases hz : a.2.degree = 0
    · have hzero : a.2 = 0 := by
        ext x
        by_contra hx
        have hx' : a.2 x ≠ 0 := hx
        have hl : a.2 x ≤ a.2.degree :=
          Finset.single_le_sum (f := a.2) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hx')
        omega
      rw [hzero, hp, mul_zero]
    · rw [ih a.1 (by omega), zero_mul]

private theorem expTerm_vanish (P Q : MvPolynomial σ ℂ) (hp : P.coeff 0 = 0)
    (hq : Q.coeff 0 = 0) (i j : ℕ) (d : σ →₀ ℕ) (hd : d.degree < i+j) :
    (C (expWeight i) * P^i * (C (expWeight j) * Q^j)).coeff d = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  have he : a.1 + a.2 = d := by simpa using ha
  rw [← he, map_add] at hd
  rw [coeff_C_mul, coeff_C_mul]
  by_cases h : a.1.degree < i
  · rw [pow_coeff_zero_below P hp i a.1 h, mul_zero, zero_mul]
  · rw [pow_coeff_zero_below Q hq j a.2 (by omega), mul_zero, mul_zero]

private theorem expBinomial (P Q : MvPolynomial σ ℂ) (n : ℕ) :
    C (expWeight n) * (P + Q)^n = ∑ i ∈ Finset.range (n+1),
      C (expWeight i) * P^i * (C (expWeight (n-i)) * Q^(n-i)) := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hw := congrArg (C (σ := σ)) (expWeight_choose (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [map_mul, map_mul, map_natCast] at hw
  calc
    _ = (C (expWeight n) * (n.choose i : MvPolynomial σ ℂ)) * (P^i * Q^(n-i)) := by ring
    _ = _ := by rw [hw]; ring

theorem phaseCoupling_exp_add_coeff (K : ℕ) (P Q : MvPolynomial σ ℂ)
    (hp : P.coeff 0 = 0) (hq : Q.coeff 0 = 0) (d : σ →₀ ℕ) (hd : d.degree < K) :
    (phaseCoupling K expWeight (P+Q)).coeff d =
      (phaseCoupling K expWeight P * phaseCoupling K expWeight Q).coeff d := by
  classical
  let f := fun i j : ℕ => (C (expWeight i) * P^i * (C (expWeight j) * Q^j)).coeff d
  calc
    _ = ∑ n ∈ Finset.range K, ∑ i ∈ Finset.range (n+1), f i (n-i) := by
      simp only [phaseCoupling, expBinomial, coeff_sum, f]
    _ = ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (K-i), f i j := expTriangle K f
    _ = ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, f i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      apply Finset.sum_subset (Finset.range_mono (Nat.sub_le K i))
      intro j _ hj
      simp only [Finset.mem_range] at hj
      exact expTerm_vanish P Q hp hq i j d (by omega)
    _ = _ := by
      simp only [phaseCoupling, Finset.sum_mul, Finset.mul_sum, coeff_sum, f]
      rw [Finset.sum_comm]

end Q484.Compression
