import Mathlib
open Finset
namespace Gaps.Fac
/- 2026-12-13 06:54:37–07:02:01 UTC. Use finite geometric sums and the
powerset and piFinset product identities to avoid enumeration. Check the
two cardinality estimates by the compiler and #print axioms. -/
private theorem half_sum (n : ℕ) : ∑ i ∈ range n, (2:ℝ)⁻¹ ^ i ≤ 2 := by
  have h := geom_sum_mul ((2:ℝ)⁻¹) n
  have : 0 ≤ (2:ℝ)⁻¹ ^ n := by positivity
  linarith

private theorem price {α : Type*} (s : Finset α) (f : α → ℕ) (x : ℝ) (hx : 1 ≤ x)
    (b : ℕ) (h : ∀ a ∈ s, f a ≤ b) :
    (s.card : ℝ) ≤ (∑ a ∈ s, x⁻¹ ^ f a) * x ^ b := by
  have hp : 0 < x := by linarith
  rw [sum_mul]
  calc
    _ = ∑ _a ∈ s, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos hp _),mul_one]
      exact pow_le_pow_right₀ hx (h a ha)

theorem eligible_bound {α : Type*} [Fintype α] (k M : ℕ) (level : α → ℕ)
    (hc : ∀ l : ℕ, (univ.filter (fun a => level a = l)).card ≤ M * 2^l)
    (s : Finset (Finset α)) (hs : ∀ t ∈ s, ∑ a ∈ t, level a ≤ 512*k) :
    (s.card : ℝ) ≤ Real.exp (2*(M:ℝ)) * (4:ℝ)^(512*k) := by
  classical
  apply (price s (fun t => ∑ a ∈ t, level a) 4 (by norm_num) (512*k) hs).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  refine (sum_le_sum_of_subset_of_nonneg (t := (univ : Finset α).powerset)
    (fun t _ => mem_powerset.mpr (subset_univ t))
    (fun t _ _ => prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [← prod_one_add]
  refine (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans (Real.exp_le_exp.mpr ?_)
  let n := (univ : Finset α).sup level + 1
  have cover : ∀ a ∈ (univ : Finset α), level a ∈ range n :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (le_sup ha))
  rw [← sum_fiberwise_of_maps_to' cover (fun l => (4:ℝ)⁻¹ ^ l)]
  calc
    _ ≤ ∑ l ∈ range n, (M:ℝ) * (2:ℝ)⁻¹ ^ l := by
      apply sum_le_sum
      intro l _
      rw [sum_const,nsmul_eq_mul]
      have h : (((univ.filter fun a => level a = l).card : ℕ) : ℝ) ≤ (M:ℝ) * 2^l :=
        by exact_mod_cast hc l
      apply (mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (4:ℝ)⁻¹ ^ l by positivity)).trans
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ ≤ 2*(M:ℝ) := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (half_sum n) (Nat.cast_nonneg (α := ℝ) M)]

theorem words_bound (k : ℕ) (s : Finset (Fin k → ℕ))
    (hs : ∀ f ∈ s, ∑ i, f i ≤ 512*k) : (s.card : ℝ) ≤ (2:ℝ)^(513*k) := by
  classical
  apply (price s (fun f => ∑ i, f i) 2 (by norm_num) (512*k) hs).trans
  rw [show 513*k = k + 512*k by omega, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have sub : s ⊆ Fintype.piFinset (fun _ : Fin k => range (512*k+1)) := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hs f hf)))
  apply (sum_le_sum_of_subset_of_nonneg sub
    (fun f _ _ => prod_nonneg fun _ _ => by positivity)).trans
  rw [sum_prod_piFinset, prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (half_sum _) _

#print axioms eligible_bound
#print axioms words_bound
end Gaps.Fac


