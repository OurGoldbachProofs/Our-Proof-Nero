import SymSieveCollisionMoment
open Finset Filter
namespace SymPrime.Sieve
noncomputable section
theorem collision_bound (C : ℝ) (hC : 0 ≤ C) (X a b : ℕ) (hX : 1 ≤ X) (hb : b ≤ X) :
    ∑ d ∈ Ico a b, collision C d ≤
      (((b-a : ℕ) : ℝ) + Real.sqrt X) * Real.exp (∑' p : ℕ, weight C p) := by
  let s := Icc 1 X
  have wt : ∀ t : Finset ℕ, 0 ≤ ∏ p ∈ t, weight C p := by
    intro t; apply prod_nonneg; intro p _; unfold weight; positivity
  have bound : ∀ t ∈ s.powerset,
      (∑ d ∈ Ico a b, if t ⊆ d.primeFactors then ∏ p ∈ t, C / (p : ℝ) else 0)
      ≤ (((b-a : ℕ) : ℝ) + Real.sqrt X) * ∏ p ∈ t, weight C p := by
    intro t ht
    have pos : ∀ p ∈ t, 0 < p := fun p hp => (mem_Icc.mp (mem_powerset.mp ht hp)).1
    let q := ∏ p ∈ t, p
    have hq : 0 < q := prod_pos pos
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    by_cases ne : ((Ico a b).filter fun d => t ⊆ d.primeFactors).Nonempty
    · have dvd : ∀ d, t ⊆ d.primeFactors → q ∣ d := fun d h =>
        dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) h) (Nat.prod_primeFactors_dvd d)
      obtain ⟨d,hd⟩ := ne
      obtain ⟨mem,sub⟩ := mem_filter.mp hd
      have small : q ≤ X := by
        by_cases h : d = 0
        · simp [h] at sub
          simpa [q,sub] using hX
        · exact (Nat.le_of_dvd (by omega : 0 < d) (dvd d sub)).trans
            ((mem_Ico.mp mem).2.le.trans hb)
      have card := card_le_card (show ((Ico a b).filter fun d => t ⊆ d.primeFactors) ⊆
          ((Ico a b).filter fun d => q ∣ d) from by
        intro d hd
        obtain ⟨m,k⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨m,dvd d k⟩)
      rw [split_weight C t pos, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (wt t)
      have sq : Real.sqrt q ≤ q := by
        have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ q by positivity)]
      have sq' : Real.sqrt q ≤ Real.sqrt X := Real.sqrt_le_sqrt (by exact_mod_cast small)
      refine le_trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr card).trans (multiple_count a b q hq)) (Real.sqrt_nonneg _)) ?_
      rw [add_mul,one_mul]
      apply add_le_add _ sq'
      exact (mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ ((b-a : ℕ) : ℝ) / q)).trans
        (div_mul_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)).le
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (wt t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_bound C hC s) (by positivity))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum bound)
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  have sub : d.primeFactors ⊆ s := by
    intro p hp
    obtain ⟨pr,dvd,ne⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨pr.pos,(Nat.le_of_dvd (by omega) dvd).trans ((mem_Ico.mp hd).2.le.trans hb)⟩
  unfold collision
  rw [prod_one_add, ← sum_filter]
  have h : (s.powerset.filter fun t => t ⊆ d.primeFactors) = d.primeFactors.powerset := by
    ext t
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right,fun e => ⟨e.trans sub,e⟩⟩
  rw [h]

theorem collision_interval (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, b ≤ X →
      ∑ d ∈ Finset.Ico a b, collision C d ≤ K * ((b-a : ℕ) : ℝ) + ε * X := by
  let K := Real.exp (∑' p : ℕ, weight C p)
  refine ⟨K,Real.exp_pos _,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((K/ε)^2)
  filter_upwards [eventually_ge_atTop (N+1)] with X hX
  intro a b hb
  have big : (K/ε)^2 ≤ (X : ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ X by omega))
  have eq := Real.sq_sqrt (show (0 : ℝ) ≤ X by positivity)
  have le : K/ε ≤ Real.sqrt X := by nlinarith [Real.sqrt_nonneg (X:ℝ)]
  have le' := (div_le_iff₀ he).mp le
  refine (collision_bound C hC X a b (by omega) hb).trans ?_
  change (_ + Real.sqrt (X:ℝ)) * K ≤ _
  nlinarith [mul_le_mul_of_nonneg_left le' (Real.sqrt_nonneg (X:ℝ)),congrArg (fun z => z * ε) eq]
#print axioms collision_interval
end
end SymPrime.Sieve
