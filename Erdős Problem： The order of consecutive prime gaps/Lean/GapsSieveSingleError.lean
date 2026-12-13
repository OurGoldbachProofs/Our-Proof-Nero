import GapsSieveSingleScalar
open Filter
namespace Gaps.Sieve

theorem single_error {α r : ℝ} (hr : 0 < r) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ Real.log N ^ A →
      (3*α)^2 * ((N:ℝ)/Real.log N^(A+1)) ≤ 0.02*r*((N:ℝ)/W) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((3*α)^2 / (0.02*r))),
    eventually_gt_atTop 1] with N h hN
  intro W hw hs
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have h' := (div_le_iff₀ (show 0 < 0.02*r by positivity)).mp h
  rw [pow_succ]
  calc
    _ ≤ (Real.log N*(0.02*r)) * ((N:ℝ)/(Real.log N^A*Real.log N)) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = 0.02*r*((N:ℝ)/Real.log N^A) := by field_simp
    _ ≤ _ := by gcongr
#print axioms single_error
end Gaps.Sieve
