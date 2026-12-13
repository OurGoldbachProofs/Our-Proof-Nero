import Mathlib
open Filter
namespace Gaps

theorem nth_bound : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤
    8 * (↑(Nat.nth Nat.Prime n / 2) : ℝ) / Real.log (Nat.nth Nat.Prime n / 2 : ℕ) := by
  obtain ⟨C, hC⟩ := eventually_atTop.1
    (Nat.isEquivalent_primeCounting.isLittleO.bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop ⌈C⌉₊, eventually_ge_atTop 2] with n hn hn2
  let x := Nat.nth Nat.Prime n
  have hx : n + 2 ≤ x := Nat.add_two_le_nth_prime n
  have hy : (1 : ℝ) < ↑(x / 2) := by exact_mod_cast (show 1 < x / 2 by omega)
  have le : (↑(x / 2) : ℝ) ≤ x := by exact_mod_cast Nat.div_le_self x 2
  have lx := Real.log_pos (hy.trans_le le)
  have est := hC (x : ℝ) ((Nat.le_ceil C).trans (by exact_mod_cast (show ⌈C⌉₊ ≤ x by omega)))
  simp only [Pi.sub_apply, Nat.floor_natCast, Real.norm_eq_abs, one_mul] at est
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg x) lx.le)] at est
  have low : n ≤ Nat.primeCounting x := by
    calc
      n = Nat.primeCounting' x := (Nat.primeCounting'_nth_eq n).symm
      _ ≤ _ := Nat.monotone_primeCounting' (Nat.le_succ x)
  have low' : (n : ℝ) ≤ Nat.primeCounting x := by exact_mod_cast low
  have upper : (n : ℝ) ≤ 2 * x / Real.log x := by
    rw [mul_div_assoc]
    linarith [(abs_le.mp est).2]
  apply (le_div_iff₀ (Real.log_pos hy)).mpr
  calc
    (n : ℝ) * Real.log (x / 2 : ℕ) ≤ n * Real.log x :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) le) (Nat.cast_nonneg n)
    _ ≤ 2 * (x : ℝ) := (le_div_iff₀ lx).mp upper
    _ ≤ 8 * (↑(x / 2) : ℝ) := by exact_mod_cast (show 2*x ≤ 8*(x/2) by omega)
#print axioms nth_bound
end Gaps
