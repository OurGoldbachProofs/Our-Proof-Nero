import Mathlib

namespace Q484.Signed
open Polynomial

variable (q : ℕ) [Fact q.Prime]

private theorem cm_unit_norm_pow (x : ℚ) (n : ℕ) :
    padicNorm q (x^n) = padicNorm q x ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,padicNorm.one]
  | succ n ih => rw [pow_succ,padicNorm.mul,ih,pow_succ]

theorem cm_unit_eval (P : Polynomial ℚ) (x : ℚ)
    (hP : ∀ i, padicNorm q (P.coeff i) ≤ 1) (hx : padicNorm q x ≤ 1) :
    padicNorm q (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine padicNorm.sum_le ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ ?_
  intro i _
  rw [padicNorm.mul,cm_unit_norm_pow]
  exact mul_le_one₀ (hP i) (pow_nonneg (padicNorm.nonneg _) _) (pow_le_one₀ (padicNorm.nonneg _) hx)

/-- Integral Bézout coefficients exclude a common zero after reduction. -/
theorem cm_unit_den (A B U V : Polynomial ℚ) (a d : ℚ) (n : ℕ)
    (bez : U*A + V*B = 1)
    (hA : ∀ i, padicNorm q (A.coeff i) ≤ 1) (hB : ∀ i, padicNorm q (B.coeff i) ≤ 1)
    (hU : ∀ i, padicNorm q (U.coeff i) ≤ 1) (hV : ∀ i, padicNorm q (V.coeff i) ≤ 1)
    (ha : padicNorm q a ≤ 1) (hd : padicNorm q d = 1) :
    max (padicNorm q (d^(2*n)*A.eval (a/d^2))) (padicNorm q (d^(2*n)*B.eval (a/d^2))) = 1 := by
  let x := a/d^2
  have hx : padicNorm q x ≤ 1 := by
    unfold x
    rw [padicNorm.div,cm_unit_norm_pow,hd,one_pow,div_one]
    exact ha
  simp only [padicNorm.mul,cm_unit_norm_pow,hd,one_pow,one_mul]
  refine le_antisymm (max_le (cm_unit_eval q A x hA hx) (cm_unit_eval q B x hB hx)) ?_
  have h := congrArg (fun P : Polynomial ℚ => P.eval x) bez
  simp only [eval_add,eval_mul,eval_one] at h
  calc
    (1 : ℚ) = padicNorm q (U.eval x * A.eval x + V.eval x * B.eval x) := by
      rw [h,padicNorm.one]
    _ ≤ max (padicNorm q (U.eval x * A.eval x)) (padicNorm q (V.eval x * B.eval x)) :=
      padicNorm.nonarchimedean
    _ ≤ max (padicNorm q (A.eval x)) (padicNorm q (B.eval x)) := by
      rw [padicNorm.mul,padicNorm.mul]
      exact max_le_max
        (mul_le_of_le_one_left (padicNorm.nonneg _) (cm_unit_eval q U x hU hx))
        (mul_le_of_le_one_left (padicNorm.nonneg _) (cm_unit_eval q V x hV hx))

theorem cm_unit_den_padic (A B U V : Polynomial ℚ) (a d : ℚ) (n : ℕ)
    (bez : U*A + V*B = 1)
    (hA : ∀ i, ‖(A.coeff i : ℚ_[q])‖ ≤ 1) (hB : ∀ i, ‖(B.coeff i : ℚ_[q])‖ ≤ 1)
    (hU : ∀ i, ‖(U.coeff i : ℚ_[q])‖ ≤ 1) (hV : ∀ i, ‖(V.coeff i : ℚ_[q])‖ ≤ 1)
    (ha : ‖(a : ℚ_[q])‖ ≤ 1) (hd : ‖(d : ℚ_[q])‖ = 1) :
    max ‖((d^(2*n)*A.eval (a/d^2) : ℚ) : ℚ_[q])‖
      ‖((d^(2*n)*B.eval (a/d^2) : ℚ) : ℚ_[q])‖ = 1 := by
  simp only [Padic.eq_padicNorm] at hA hB hU hV ha hd ⊢
  have h := cm_unit_den q A B U V a d n bez (fun i => by exact_mod_cast hA i)
    (fun i => by exact_mod_cast hB i) (fun i => by exact_mod_cast hU i)
    (fun i => by exact_mod_cast hV i) (by exact_mod_cast ha) (by exact_mod_cast hd)
  exact_mod_cast h

end Q484.Signed

