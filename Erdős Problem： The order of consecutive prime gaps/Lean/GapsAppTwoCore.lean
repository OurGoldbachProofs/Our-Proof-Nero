import Mathlib
open Filter Topology
namespace GapsApp
open scoped Classical

theorem linear_of_rare_fall (D : ℕ → ℕ)
    (dense : ∀ᶠ n : ℕ in atTop, (1-(1/2 : ℝ)) * n ≤
      ((Finset.range n).filter (fun i => D i ≠ D (i+1))).card)
    (rare : ¬ ∃ᶠ n in atTop, D n > D (n+1)) :
    ∀ᶠ n : ℕ in atTop, (1/4 : ℝ)*n ≤ D n := by
  obtain ⟨N,mono⟩ := eventually_atTop.1 (not_frequently.mp rare)
  have bound (n : ℕ) (hn : N ≤ n) :
      ((Finset.range n).filter (fun i => D i ≠ D (i+1))).card ≤ N + D n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_trans (Finset.card_filter_le _ _) (by simp)
    | succ m hm ih =>
      have hm' := mono m hm
      rw [Finset.range_add_one, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · omega
  filter_upwards [dense,eventually_ge_atTop (4*N)] with n hd hn
  have b := bound n (by omega)
  have e : (((Finset.range n).filter (fun i => D i ≠ D (i+1))).card : ℝ)
      ≤ (N : ℝ) + D n := by exact_mod_cast b
  have f : (4:ℝ)*N ≤ n := by exact_mod_cast hn
  linarith

theorem frequent_rise (D : ℕ → ℕ) (a : ℕ → ℤ)
    (step : ∀ n, a (n+1) = a n + D n)
    (asymp : Tendsto (fun n : ℕ => (a n : ℝ) / (n * Real.log n)) atTop (𝓝 1)) :
    ∃ᶠ n in atTop, D n < D (n+1) := by
  by_contra rare
  obtain ⟨N,mono⟩ := eventually_atTop.1 (not_frequently.mp rare)
  have bound (n : ℕ) (hn : N ≤ n) : D n ≤ D N ∧
      (a n : ℝ) ≤ |(a N : ℝ)| + n * (D N : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl, (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))⟩
    | succ m hm ih =>
      refine ⟨le_trans (le_of_not_gt (mono m hm)) ih.1,?_⟩
      have le : (D m : ℝ) ≤ D N := by exact_mod_cast ih.1
      rw [step]
      push_cast
      linarith [ih.2]
  have lg : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hN,hn,hl,ha⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop (1:ℕ)).and
      ((lg.eventually (eventually_gt_atTop (2*(|(a N : ℝ)| + D N)))).and
        (asymp.eventually (Ioi_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)))))).exists
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have l : 0 < Real.log n := lt_of_le_of_lt (by positivity) hl
  have h' := (lt_div_iff₀ (mul_pos (by linarith : (0:ℝ) < n) l)).mp ha
  nlinarith [(bound n hN).2, abs_nonneg (a N : ℝ)]
end GapsApp

