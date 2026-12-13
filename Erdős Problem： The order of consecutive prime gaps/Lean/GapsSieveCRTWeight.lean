import Mathlib

open Finset Filter
namespace Gaps.Sieve

private theorem step_bound (C X : ℕ) :
    ∑ q ∈ Icc 1 X, ((C : ℝ) + 1)^q.primeFactors.card / q ≤
    (∑ q ∈ Icc 1 X, (C : ℝ)^q.primeFactors.card / q) * ∑ i ∈ Icc 1 X, (i : ℝ)⁻¹ := by
  let S := (Icc 1 X).sigma (fun q => q.primeFactors.powerset)
  let f : (Σ _ : ℕ, Finset ℕ) → ℕ × ℕ :=
    fun z => (∏ p ∈ z.2, p, z.1 / ∏ p ∈ z.2, p)
  have spec : ∀ z ∈ S, (f z).1 * (f z).2 = z.1 ∧ (f z).1.primeFactors = z.2 := by
    intro z hz
    have sub := mem_powerset.mp (mem_sigma.mp hz).2
    exact ⟨Nat.mul_div_cancel' ((prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
      z.1.prod_primeFactors_dvd), Nat.primeFactors_prod fun p hp =>
        Nat.prime_of_mem_primeFactors (sub hp)⟩
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    have a := spec x hx
    rw [e] at a
    obtain ⟨xh,xt⟩ := x
    obtain ⟨yh,yt⟩ := y
    exact Sigma.ext (a.1.symm.trans (spec _ hy).1) (heq_of_eq (a.2.symm.trans (spec _ hy).2))
  have sub : S.image f ⊆ Icc 1 X ×ˢ Icc 1 X := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    have h := mem_Icc.mp (mem_sigma.mp hz).1
    rw [← (spec z hz).1] at h
    have p := Nat.pos_of_mul_pos_right h.1
    have q := Nat.pos_of_mul_pos_left h.1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨p,(Nat.le_mul_of_pos_right _ q).trans h.2⟩,
      mem_Icc.mpr ⟨q,(Nat.le_mul_of_pos_left _ p).trans h.2⟩⟩
  rw [sum_mul_sum, ← sum_product']
  refine le_trans (b := ∑ p ∈ S.image f, (C : ℝ)^p.1.primeFactors.card / p.1 * (p.2 : ℝ)⁻¹)
    ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  rw [sum_image inj]
  unfold S
  rw [sum_sigma]
  apply sum_le_sum
  intro q hq
  rw [← prod_const, prod_add_one (f := fun _ => (C : ℝ)), sum_div]
  apply sum_le_sum
  intro s hs
  have h := spec ⟨q,s⟩ (mem_sigma.mpr ⟨hq,hs⟩)
  rw [prod_const, h.2, show (↑q : ℝ) = _ from congrArg Nat.cast h.1.symm, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

theorem omega_harmonic (C X : ℕ) :
    ∑ q ∈ Icc 1 X, (C : ℝ)^q.primeFactors.card / q ≤ (1 + Real.log X)^C := by
  induction C with
  | zero =>
    rw [pow_zero]
    by_cases h : X = 0
    · simp [h]
    rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)]
    · simp
    intro q hq ne
    have hn := (mem_Icc.mp hq).1
    have hq' : q.primeFactors.card ≠ 0 := by
      rw [Ne,card_eq_zero,Nat.primeFactors_eq_empty]
      omega
    simp [hq']
  | succ C ih =>
    rw [Nat.cast_succ, pow_succ]
    have h := harmonic_le_one_add_log X
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact (step_bound C X).trans (mul_le_mul ih h (by positivity)
      (by have := Real.log_natCast_nonneg X; positivity))

theorem omega_average (C X : ℕ) :
    ∑ q ∈ Icc 1 X, (C : ℝ)^q.primeFactors.card ≤ X * (1 + Real.log X)^C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (omega_harmonic C X) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have h : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
  rw [← mul_div_assoc, le_div_iff₀ h, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hq).2) (by positivity)

#print axioms omega_average
theorem weighted_bv (B C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, X ≤ N → ∀ d : ℕ → ℝ,
      (∀ q ∈ Icc 1 X, 0 ≤ d q) →
      (∀ q ∈ Icc 1 X, d q ≤ 10*(N:ℝ)*(1+Real.log N)^2/q) →
      (∑ q ∈ Icc 1 X, d q) ≤ N/(Real.log N)^(2*B+C^2+3) →
      (∑ q ∈ Icc 1 X, (C:ℝ)^q.primeFactors.card*d q) ≤ N/(Real.log N)^B := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (10*2^(2+C^2))),
    ht.eventually (eventually_ge_atTop 1)] with N hN h1
  intro X hX d nn hpt hb
  have pos : 0 < Real.log N := by linarith
  have hu : (∑ q ∈ Icc 1 X, ((C:ℝ)^q.primeFactors.card)^2*d q) ≤
      10*(N:ℝ)*(1+Real.log N)^2*(1+Real.log N)^(C^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (omega_harmonic (C^2) N) (by positivity))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc (le_refl 1) hX) (by intros; positivity))
    apply sum_le_sum
    intro q hq
    refine le_trans (mul_le_mul_of_nonneg_left (hpt q hq) (sq_nonneg _)) ?_
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    exact le_of_eq (by ring)
  have bound : 10*(1+Real.log N)^(2+C^2) ≤ (Real.log N)^(C^2+3) := by
    calc
      _ ≤ 10*(2*Real.log N)^(2+C^2) := by gcongr; linarith
      _ = 10*2^(2+C^2)*(Real.log N)^(2+C^2) := by rw [mul_pow, mul_assoc]
      _ ≤ Real.log N * (Real.log N)^(2+C^2) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by rw [← pow_succ',show 2+C^2+1=C^2+3 by omega]
  apply le_of_sq_le_sq _ (by positivity)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc 1 X)
    (r := fun q => (C:ℝ)^q.primeFactors.card*d q)
    (g := fun q => ((C:ℝ)^q.primeFactors.card)^2*d q)
    nn (fun q hq => mul_nonneg (sq_nonneg _) (nn q hq))
    (fun _ _ => le_of_eq (by ring))
  refine le_trans (cs.trans (mul_le_mul hb hu (sum_nonneg fun q hq => mul_nonneg (sq_nonneg _) (nn q hq)) (by positivity))) ?_
  calc
    _ = (N:ℝ)/(Real.log N)^(2*B+C^2+3) * (N*(10*(1+Real.log N)^(2+C^2))) := by
      rw [pow_add (1+Real.log N)]
      ring
    _ ≤ (N:ℝ)/(Real.log N)^(2*B+C^2+3) * (N*(Real.log N)^(C^2+3)) := by gcongr
    _ = _ := by
      rw [Nat.add_assoc (2*B),pow_add, Nat.mul_comm 2 B,pow_mul]
      field_simp
#print axioms weighted_bv
end Gaps.Sieve
