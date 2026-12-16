import Mathlib

/-! Lines 4792–4808. Clear the negative exponents of a Laurent
polynomial supported on [-d,d] before evaluating at the interpolation nodes. -/

namespace Q484.Readout

open Polynomial
noncomputable section

def shiftedPoly (d : ℕ) (u : Fin (2*d+1) → ℂ) : ℂ[X] :=
  ∑ i, C (u i) * X ^ i.val

theorem shiftedPoly_natDegree_le (d : ℕ) (u : Fin (2*d+1) → ℂ) :
    (shiftedPoly d u).natDegree ≤ 2*d := by
  unfold shiftedPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by rw [Polynomial.natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt)

theorem shiftedPoly_degree_le (d : ℕ) (u : Fin (2*d+1) → ℂ) :
    (shiftedPoly d u).degree ≤ ↑(2*d : ℕ) :=
  Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (shiftedPoly_natDegree_le d u))

theorem shiftedPoly_eval (d : ℕ) (u : Fin (2*d+1) → ℂ) (z : ℂ) (hz : z ≠ 0) :
    (shiftedPoly d u).eval z = z ^ d * ∑ i, u i * z ^ ((i.val : ℤ) - d) := by
  rw [shiftedPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_left_comm, zpow_sub₀ hz,
    zpow_natCast, zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero d hz)]

def digitPoly (d : ℕ) (u : Fin (2*d+1) → ℤ) : ℂ[X] :=
  shiftedPoly d (fun i => (u i : ℂ))

theorem digitPoly_integer (d : ℕ) (u : Fin (2*d+1) → ℤ) :
    ∀ n, ∃ a : ℤ, (digitPoly d u).coeff n = (a : ℂ) := by
  intro n
  let p : ℤ[X] := ∑ i, C (u i) * X ^ i.val
  refine ⟨p.coeff n, ?_⟩
  have hp : digitPoly d u = p.map (Int.castRingHom ℂ) := by
    simp [digitPoly, shiftedPoly, p, Polynomial.map_sum]
  rw [hp, Polynomial.coeff_map]
  rfl

theorem digitPoly_natDegree_le (d : ℕ) (u : Fin (2*d+1) → ℤ) :
    (digitPoly d u).natDegree ≤ 2*d :=
  shiftedPoly_natDegree_le d _

theorem digitPoly_degree_le (d : ℕ) (u : Fin (2*d+1) → ℤ) :
    (digitPoly d u).degree ≤ ↑(2*d : ℕ) :=
  shiftedPoly_degree_le d _

theorem digitPoly_eval (d : ℕ) (u : Fin (2*d+1) → ℤ) (z : ℂ) (hz : z ≠ 0) :
    (digitPoly d u).eval z = z ^ d * ∑ i, (u i : ℂ) * z ^ ((i.val : ℤ) - d) :=
  shiftedPoly_eval d (fun i => (u i : ℂ)) z hz

end
end Q484.Readout
