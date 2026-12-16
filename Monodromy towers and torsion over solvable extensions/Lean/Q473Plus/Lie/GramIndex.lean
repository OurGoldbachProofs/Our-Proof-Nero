import Mathlib

namespace Q473Plus.Lie.Nearby
open Matrix
variable {I V : Type} [Fintype I] [DecidableEq I] [CommRing V]

theorem gram_index (T M G : Matrix I I V) (p : V) (a : ℕ)
    (gram : G = Tᵀ * M * T) (hd : G.det ∣ p ^ a) :
    T.det ^ 2 ∣ p ^ a ∧ ∀ v : I → V, ∃ w : I → V, T *ᵥ w = T.det • v := by
  constructor
  · apply dvd_trans _ hd
    refine ⟨M.det, ?_⟩
    rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq, mul_right_comm]
  · intro v
    refine ⟨T.adjugate *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

end Q473Plus.Lie.Nearby
