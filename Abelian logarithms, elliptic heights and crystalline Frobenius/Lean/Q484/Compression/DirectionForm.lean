import Mathlib

namespace Q484.Compression

variable {γ τ : Type*} [Fintype γ]

def directionDelta (v : γ → τ → ℤ) (x : γ → ℤ) : τ → ℤ :=
  fun t => ∑ g, x g * v g t

theorem directionForm (v : γ → τ → ℤ) (z : (τ → ℤ) →+ ℂ) (x : γ → ℤ) :
    ∑ g, (x g : ℂ) * z (v g) = z (fun t => ∑ g, x g * v g t) := by
  have h : (fun t => ∑ g, x g * v g t) = ∑ g, x g • v g := by
    funext t
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_zsmul, zsmul_eq_mul]

theorem directionDelta_natAbs_le (v : γ → τ → ℤ) (x : γ → ℤ) (t : τ) :
    (directionDelta v x t).natAbs ≤ ∑ g, (x g).natAbs * (v g t).natAbs := by
  classical
  unfold directionDelta
  induction (Finset.univ : Finset γ) using Finset.induction_on with
  | empty => simp
  | @insert g s hg ih =>
    rw [Finset.sum_insert hg, Finset.sum_insert hg]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.add_le_add_left ih _

end Q484.Compression
