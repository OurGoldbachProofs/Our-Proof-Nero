import Mathlib

open Finset
namespace Gaps.Overlap

theorem logPrimeSum (z : ℕ) (hz : 2 ≤ z) :
    (∑ p ∈ (z+1).primesBelow, Real.log p / p) ≤ 2 * Real.log z := by
  have hz' : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have sub : (z+1).primesBelow ⊆ z.factorial.primeFactors := by
    intro p hp
    obtain ⟨hl,pr⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos (by omega),Nat.factorial_ne_zero z⟩
  have pos : ∀ p ∈ z.factorial.primeFactors, 0 < (p : ℝ) :=
    fun _ h => by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  apply le_of_mul_le_mul_left _ hz'
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ (z+1).primesBelow, 2 * Real.log ((p : ℝ) ^ z.factorial.factorization p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,pr⟩ := Nat.mem_primesBelow.mp hp
      have div : z / p ≤ z.factorial.factorization p := by
        rw [Nat.factorization_factorial pr (show Nat.log p z < Nat.log p z + 2 by omega)]
        simpa using single_le_sum (f := fun i => z / p ^ i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p z + 2) by simp)
      have hd := Nat.div_add_mod z p
      have hmod := Nat.mod_lt z pr.pos
      have hpz : p ≤ z := by omega
      have hge : p ≤ p * (z / p) := Nat.le_mul_of_pos_right p (Nat.div_pos hpz pr.pos)
      have hmul := Nat.mul_le_mul_left p div
      have h : (z : ℝ) ≤ 2 * z.factorial.factorization p * (p:ℝ) := by
        exact_mod_cast (show z ≤ 2 * z.factorial.factorization p * p by
          rw [mul_assoc, mul_comm (z.factorial.factorization p)]
          omega)
      rw [Real.log_pow, ← mul_div_assoc, div_le_iff₀ (pos p (sub hp))]
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast pr.one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right h hlog]
    _ ≤ ∑ p ∈ z.factorial.primeFactors, 2 * Real.log ((p : ℝ) ^ z.factorial.factorization p) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le
      exact mul_nonneg (by norm_num) (Real.log_nonneg (one_le_pow₀ h1))
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Real.log_prod (fun p hp => pow_ne_zero _ (pos p hp).ne')]
      have eq : (∏ p ∈ z.factorial.primeFactors, (p:ℝ)^z.factorial.factorization p) =
          (z.factorial : ℝ) := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero z)).symm
      rw [eq]
      have h := Real.log_le_log (show 0 < (z.factorial:ℝ) by positivity)
        (show (z.factorial:ℝ) ≤ (z:ℝ)^z by exact_mod_cast Nat.factorial_le_pow z)
      rw [Real.log_pow] at h
      linarith

theorem primeProd (z : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ (z+1).primesBelow, (1 - 1/(p:ℝ))) ≤ 1 / Real.log z := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n:ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have small : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [one_div,inv_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1)
      (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric small (z+1)).2
  let e : ↥(Icc 1 z) ↪ ↥(Nat.smoothNumbers (z+1)) :=
    ⟨fun i => ⟨i.val, Nat.mem_smoothNumbers'.mpr (fun p _ hd => by
      obtain ⟨h1,h2⟩ := mem_Icc.mp i.property
      exact Nat.lt_succ_of_le ((Nat.le_of_dvd h1 hd).trans h2))⟩,
      fun _ _ he => Subtype.ext (congrArg (fun t : ↥(Nat.smoothNumbers (z+1)) => t.val) he)⟩
  have lower := sum_le_hasSum ((Icc 1 z).attach.map e)
    (fun i _ => show 0 ≤ ((i.val:ℕ):ℝ)⁻¹ by positivity) h
  rw [sum_map] at lower
  have H := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at H
  simp only [Rat.cast_inv,Rat.cast_natCast] at H
  rw [← Finset.sum_attach] at H
  have hz1 : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hlog := Real.log_pos hz1
  have hle : Real.log z ≤ ∏ p ∈ (z+1).primesBelow, (1 - f p)⁻¹ :=
    (Real.log_le_log (by positivity) (by push_cast; linarith : (z:ℝ) ≤ ((z+1:ℕ):ℝ))).trans
      (H.trans lower)
  rw [Finset.prod_inv_distrib] at hle
  have hpos : 0 < ∏ p ∈ (z+1).primesBelow, (1 - f p) := by
    refine prod_pos fun p hp => sub_pos.mpr ?_
    exact (le_abs_self _).trans_lt (by rw [← Real.norm_eq_abs]; exact small (Nat.prime_of_mem_primesBelow hp))
  rw [← one_div, le_div_iff₀ hpos, mul_comm] at hle
  apply (le_div_iff₀ hlog).mpr
  simp only [one_div]
  exact hle

#print axioms logPrimeSum
#print axioms primeProd
end Gaps.Overlap
