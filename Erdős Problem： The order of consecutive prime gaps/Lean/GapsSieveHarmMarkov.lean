import Mathlib
open Finset Filter
namespace Gaps.Sieve
noncomputable section

def smoothCut (D d T : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 T, if d*m ≤ T ∧ m.primeFactors ⊆ D.primeFactors then (m:ℝ)⁻¹ else 0

theorem smooth_markov {D d T : ℕ} {a L r : ℝ} (hd : 0 < d) (hl : 0 < L)
    (large : ∀ m : ℕ, T < d*m → L ≤ Real.log m)
    (h : HasSum (fun n : ℕ => if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors then (n:ℝ)⁻¹ else 0) a)
    (moment : ∀ s : Finset ℕ, (∑ n ∈ s, if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors
      then Real.log n / n else 0) ≤ a * (r * L)) :
    (1-r)*a ≤ smoothCut D d T ∧ smoothCut D d T ≤ a := by
  classical
  let f (n : ℕ) : ℝ := if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors then (n:ℝ)⁻¹ else 0
  let g (n : ℕ) : ℝ := if d*n ≤ T ∧ n.primeFactors ⊆ D.primeFactors then (n:ℝ)⁻¹ else 0
  have upper : smoothCut D d T ≤ a := by
    have b : ∑ i ∈ Icc 1 T, f i ≤ a := by
      refine ge_of_tendsto (show Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) atTop (nhds a) from h) ?_
      filter_upwards [eventually_ge_atTop (Icc 1 T)] with s hs
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold f; split <;> positivity)
    apply le_trans _ b
    unfold smoothCut f
    refine Finset.sum_le_sum fun i hi => ?_
    have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1
    simp only [this, ne_eq, not_false_eq_true, true_and]
    split <;> split <;> first | positivity | exact le_rfl | tauto
  refine ⟨?_,upper⟩
  have lim : Tendsto (fun s : Finset ℕ => L * ∑ n ∈ s, f n) atTop (nhds (L*a)) :=
    tendsto_const_nhds.mul h
  have bound : L*a ≤ L * smoothCut D d T + a * (r*L) := by
    apply le_of_tendsto lim
    filter_upwards with s
    have sub : ∑ n ∈ s ∩ Icc 1 T, g n ≤ smoothCut D d T :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun n _ _ => by unfold g; split <;> positivity)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left sub hl.le) (moment s))
    have ie : s ∩ Icc 1 T = s.filter (fun n => n ∈ Icc 1 T) := by ext; simp
    rw [ie, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    unfold f g
    by_cases hn0 : n = 0
    · simp [hn0]
    by_cases hp : n.primeFactors ⊆ D.primeFactors
    · have nonneg := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
      by_cases ht : d*n ≤ T
      · have hm : n ∈ Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,
          le_trans (Nat.le_mul_of_pos_left _ hd) ht⟩
        simp only [hn0,hp,ht,hm,ne_eq,not_false_eq_true,and_self,ite_true]
        exact le_add_of_nonneg_right (by positivity)
      · have hle := mul_le_mul_of_nonneg_right (large n (lt_of_not_ge ht)) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
        simpa [hn0,hp,ht,div_eq_mul_inv] using hle
    · simp [hp]
  apply le_of_mul_le_mul_left _ hl
  linarith
end
end Gaps.Sieve
