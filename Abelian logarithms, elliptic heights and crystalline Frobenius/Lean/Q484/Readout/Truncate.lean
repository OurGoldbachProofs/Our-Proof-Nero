import Mathlib

namespace Q484.Readout

open Polynomial Finset

/-- Lines 4792–4808. The Laurent polynomial is represented by X^(-r) p. -/
noncomputable def truncateAt (r m : ℕ) : Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun p := (p.eval 2 - ∑ i ∈ range (r-m), p.coeff i * 2^i) / 2^r
  map_add' p q := by
    simp only [eval_add, coeff_add, add_mul, sum_add_distrib]
    ring
  map_smul' c p := by
    rw [eval_smul]; simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, coeff_C_mul, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    ring

theorem truncateAt_apply (r m : ℕ) (p : Polynomial ℂ) :
    truncateAt r m p = (p.eval 2 - ∑ i ∈ range (r-m), p.coeff i * 2^i) / 2^r := rfl

theorem truncateAt_integral (r m : ℕ) (p : Polynomial ℂ) (hm : m ≤ r)
    (hp : ∀ i, ∃ n : ℤ, p.coeff i = (n : ℂ)) :
    ∃ n : ℤ, (2 : ℂ)^m * truncateAt r m p = (n : ℂ) := by
  choose a ha using hp
  refine ⟨∑ i ∈ range (p.natDegree + 1), a (r-m+i) * 2^i, ?_⟩
  have he : p.eval 2 = ∑ i ∈ range (r-m+(p.natDegree+1)), p.coeff i * 2^i := by
    exact Polynomial.eval_eq_sum_range' (p := p) (n := r-m+(p.natDegree+1)) (by omega) 2
  rw [truncateAt_apply, he, Finset.sum_range_add, add_sub_cancel_left,
    ← mul_div_assoc, div_eq_iff (by norm_num : (2 : ℂ)^r ≠ 0)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, pow_add]
  have hpow : (2 : ℂ)^r = 2^m * 2^(r-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hpow]
  ring

end Q484.Readout


