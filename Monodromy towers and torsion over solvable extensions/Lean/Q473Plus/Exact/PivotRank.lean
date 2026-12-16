import Mathlib
namespace Q473Plus.Exact
open Matrix Module
variable {K N : Type} [Field K] [CharZero K] [Fintype N] [DecidableEq N]

theorem pivot_rank (P : Module.End K (N → K)) (proj : ∀ x, P (P x) = P x)
    (A U : Matrix N N K) (hu : U * A = 1)
    (r : N → ℚ) (eigen : ∀ j, P (fun i => A i j) =
      if 0 < r j then (fun i => A i j) else 0) :
    Fintype.card {j // 0 < r j} = finrank K (LinearMap.range P) := by
  have idem : IsIdempotentElem P := LinearMap.ext proj
  have diag : LinearMap.toMatrix' P * A =
      A * diagonal (fun j => if 0 < r j then (1 : K) else 0) := by
    ext i j
    have e := congrFun (eigen j) i
    rw [← Matrix.toLin'_toMatrix' P,Matrix.toLin'_apply] at e
    rw [Matrix.mul_diagonal]
    change (LinearMap.toMatrix' P *ᵥ fun k => A k j) i = _
    rw [e]
    split <;> simp
  have ht : LinearMap.trace K _ P = (Fintype.card {j // 0 < r j} : K) := by
    rw [← Matrix.toLin'_toMatrix' P, Matrix.trace_toLin'_eq,← Matrix.mul_one (LinearMap.toMatrix' P),
      ← (mul_eq_one_comm.mp hu),← Matrix.mul_assoc,diag,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc,hu,one_mul,Matrix.trace_diagonal]
    simp [Fintype.card_subtype]
  rw [((LinearMap.isProj_range_iff_isIdempotentElem P).mpr idem).trace] at ht
  exact_mod_cast ht.symm
end Q473Plus.Exact
