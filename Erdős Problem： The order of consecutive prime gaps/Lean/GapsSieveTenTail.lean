import Mathlib
open Finset Filter
namespace Gaps.Sieve

theorem tensor_tail {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ w : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, w < p) →
      (∑ D ∈ P.powerset.erase ∅, ∏ p ∈ D, C / (p : ℝ)^2) ≤ ε := by
  have hs : Summable (fun n : ℕ => C / (n : ℝ)^2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)).mul_left C
  have hlog := Real.log_pos (show 1 < 1 + ε by linarith)
  obtain ⟨w,hw⟩ := (hs.hasSum.tendsto_sum_nat.eventually
    (Ioi_mem_nhds (sub_lt_self _ hlog))).exists
  refine ⟨w, fun P hp => ?_⟩
  have hd : Disjoint (range w) P := disjoint_left.mpr fun p h h' =>
    lt_asymm (mem_range.mp h) (hp p h')
  have hu := hs.sum_le_tsum (range w ∪ P) (fun n _ => by positivity)
  rw [sum_union hd] at hu
  change (∑' n : ℕ, C / (n : ℝ)^2) - Real.log (1 + ε) <
    ∑ n ∈ range w, C / (n : ℝ)^2 at hw
  have h : (∑ n ∈ P, C / (n : ℝ)^2) ≤ Real.log (1 + ε) := by linarith
  have hb : (∑ D ∈ P.powerset, ∏ p ∈ D, C / (p : ℝ)^2) ≤ 1 + ε := by
    rw [← prod_one_add]
    apply (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by positivity))
  rw [← sum_erase_add _ _ (show ∅ ∈ P.powerset by simp), prod_empty] at hb
  linarith

#print axioms tensor_tail
end Gaps.Sieve
