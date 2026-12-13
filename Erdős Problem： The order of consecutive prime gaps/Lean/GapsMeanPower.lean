import GapsMeanProd
open Finset
namespace Gaps

private theorem factor_power (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    (1 + 2 / x)^n ≤ 1 + (3^n - 1) / x := by
  have pos : 0 < x := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + 2 / x)).trans ?_
    have three : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr three) (sub_nonneg.mpr hx)]

theorem diffWeight_power (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (d : ℕ) :
    diffWeight P 2 d ^ n ≤ diffWeight P (3^n) d := by
  unfold diffWeight
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    rw [prod_insert hn,prod_insert hn,mul_pow]
    have h := mem_insert_self p P
    refine mul_le_mul ?_ (ih (fun q hq => hp q (mem_insert_of_mem hq)))
      (pow_nonneg (diffWeight_nonneg P (by norm_num) d) n) (by split <;> positivity)
    split
    · refine (factor_power p (by exact_mod_cast (hp p h).pos) n).trans ?_
      gcongr <;> linarith
    · simp

#print axioms diffWeight_power
end Gaps
