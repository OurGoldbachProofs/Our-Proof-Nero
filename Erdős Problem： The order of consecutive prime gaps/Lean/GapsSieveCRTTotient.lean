import Mathlib
open Finset
namespace Gaps.Sieve

theorem totient_ratio_le {N q : ℕ} (hq : 1 ≤ q) (hn : q ≤ N) :
    (q : ℝ) / q.totient ≤ (1 + Real.log N)^2 := by
  have he : (q.totient:ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    simpa [div_eq_iff (Nat.cast_ne_zero.mpr (by omega : q ≠ 0) : (q : ℝ) ≠ 0), mul_comm]
      using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
  have hp : ∀ s ∈ q.primeFactors.powerset, (∏ p ∈ s, p).primeFactors = s := by
    intro s hs
    exact Nat.primeFactors_prod fun p h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
  have hb : (∏ p ∈ q.primeFactors, (1 + (p:ℝ)⁻¹)) ≤ 1 + Real.log N := by
    rw [prod_one_add]
    simp only [prod_inv_distrib]
    have hc : ∀ s : Finset ℕ, (∏ p ∈ s, (p:ℝ)) = ((∏ p ∈ s, p):ℕ) :=
      fun s => (Nat.cast_prod (fun p : ℕ => p) s).symm
    simp_rw [hc]
    rw [← sum_image (f := fun n : ℕ => (n:ℝ)⁻¹) (g := fun s : Finset ℕ => ∏ p ∈ s, p)
      (show Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ↑q.primeFactors.powerset from
        fun x hx y hy h => (hp x hx).symm.trans ((congrArg Nat.primeFactors h).trans (hp y hy)))]
    apply le_trans _ (harmonic_le_one_add_log N)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    have hdvd := (prod_dvd_prod_of_subset s q.primeFactors (fun p => p)
      (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd q)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hq,(Nat.le_of_dvd hq hdvd).trans hn⟩
  rw [← inv_div, he, ← prod_inv_distrib]
  apply le_trans _ (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) hb 2)
  rw [← prod_pow]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le))
  intro p hp
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : 0 < (p:ℝ) := by linarith
  rw [inv_le_iff_one_le_mul₀ (by exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ)<p)))]
  field_simp
  nlinarith

#print axioms totient_ratio_le
end Gaps.Sieve
