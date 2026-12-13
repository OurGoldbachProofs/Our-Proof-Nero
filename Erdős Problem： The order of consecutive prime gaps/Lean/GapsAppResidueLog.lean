import Mathlib
open Filter Topology
namespace GapsApp

theorem residue_log (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n ∧ Real.log n ≤ Real.log (n+h : ℕ) ∧
      Real.log (n+h : ℕ) ≤ Real.log n + 1 ∧
      Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log (n+h : ℕ)) ∧
      Real.sqrt (Real.log (n+h : ℕ)) ≤ Real.sqrt (Real.log n) + 1 := by
  filter_upwards [eventually_ge_atTop h, eventually_ge_atTop 1] with n hn hn'
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have lo := Real.log_nonneg hp'
  have mono := Real.log_le_log hp (show (n : ℝ) ≤ ((n+h : ℕ) : ℝ) by
    exact_mod_cast Nat.le_add_right n h)
  have bound : Real.log (n+h : ℕ) ≤ Real.log n + 1 := by
    have hn2 : (h : ℝ) ≤ n := by exact_mod_cast hn
    have lim := Real.log_le_log (show (0 : ℝ) < ((n+h : ℕ) : ℝ) by push_cast; positivity)
      (show ((n+h : ℕ) : ℝ) ≤ n * (2 : ℝ) by push_cast; linarith)
    rw [Real.log_mul hp.ne' (by norm_num)] at lim
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine ⟨lo,mono,bound,Real.sqrt_le_sqrt mono, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  nlinarith [Real.sq_sqrt lo, Real.sqrt_nonneg (Real.log n)]

theorem residue_growth (D : ℕ → ℕ) (C : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, Real.log n ≤ D n ∧
      (D n : ℝ) ≤ Real.log n + C * Real.sqrt (Real.log n) + 2) :
    Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have diverge : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hd, diverge.eventually (eventually_gt_atTop 1),
    diverge.eventually (eventually_gt_atTop (((C+2)/ε)^2))] with n hn hpos hlarge
  change 1 < Real.log n at hpos
  change ((C+2)/ε)^2 < Real.log n at hlarge
  have hp : 0 < Real.log n := by linarith
  have sq := Real.sq_sqrt hp.le
  have nn := Real.sqrt_nonneg (Real.log n)
  have hs : 1 ≤ Real.sqrt (Real.log n) := by nlinarith
  have hε : (C+2)/ε < Real.sqrt (Real.log n) := by nlinarith
  have b := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hε) (by linarith : 0 < Real.sqrt (Real.log n))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((one_le_div hp).mpr hn.1)), sub_lt_iff_lt_add,
    div_lt_iff₀ hp]
  linarith [hn.2,congrArg (fun x : ℝ => ε * x) sq]

#print axioms residue_log
#print axioms residue_growth
end GapsApp
