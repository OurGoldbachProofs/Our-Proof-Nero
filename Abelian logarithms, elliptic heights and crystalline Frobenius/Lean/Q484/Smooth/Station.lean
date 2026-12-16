import Q484.Smooth.Cyclic
import Q484.Smooth.ArcRank

namespace Q484.Smooth

open Finset

/-- Direct comparison on the columns of the character matrix. -/
theorem smoothStation (n j N : ℕ) [NeZero N] (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i a => cyclicWave a i)
    let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun a =>
      (correctedHalf centeredLength (cosineDensity n) δ b
        ((2 : ℝ)^j * (a.val / (N : ℝ))) : ℂ))
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      ((W * C - (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) * W).rank : ℝ)
        ≤ 8 * δ * N + 4 * (2 : ℝ)^j := by
  intro W C
  obtain ⟨w,u,hw,he⟩ := cyclicBit_test n j b N
  refine ⟨w,u,hw,?_⟩
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun a =>
    (halfConvolution centeredLength (cosineDensity n) b
      ((2 : ℝ)^j * (a.val / (N : ℝ))) : ℂ))
  have eq : (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) * W = W * B := by
    rw [Finset.sum_mul]
    ext i a
    have h := congrFun (he a) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
    simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      B, Matrix.mul_diagonal, W, Matrix.of_apply]
    rw [mul_comm (cyclicWave a i)]
    simpa only [Matrix.mul_apply, W, Matrix.of_apply] using h
  rw [eq, ← Matrix.mul_sub]
  have hr := rank_correctedHalf_sub centeredLength (cosineDensity n) δ b N (2^j)
    (Nat.pos_of_ne_zero (NeZero.ne N)) (by positivity) hδ
  refine (Nat.cast_le.mpr (Matrix.rank_mul_le_right W (C - B))).trans ?_
  simpa only [C, B, Nat.cast_pow, Nat.cast_ofNat] using hr

end Q484.Smooth
