import Mathlib

namespace Q484.Rank

open Matrix

/-- §10, lines 4067–4074. The same template gives the logarithm matrix
at (u, iu) and the rational structural matrix at (t₁, t₂). -/
def counterMatrix {K : Type*} [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, b; b, -a]

theorem counter_rank_one {K : Type*} [Field K] {u i : K} (hu : u ≠ 0)
    (hi : i ^ 2 = -1) : (counterMatrix u (i * u)).rank = 1 := by
  let L : Matrix (Fin 2) (Fin 1) K := !![u; i * u]
  let R : Matrix (Fin 1) (Fin 2) K := !![1, i]
  have h : L * R = counterMatrix u (i * u) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [L, R, counterMatrix, Matrix.mul_apply]
    all_goals first | ring1 | rw [show i * u * i = i ^ 2 * u by ring, hi, neg_one_mul]
  apply le_antisymm
  · rw [← h]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  · let A : Matrix (Fin 1) (Fin 2) K := !![1, 0]
    let B : Matrix (Fin 2) (Fin 1) K := !![1; 0]
    have hd : (A * counterMatrix u (i * u) * B).det ≠ 0 := by
      simp [Matrix.det_fin_one, A, B, Matrix.mul_apply, Fin.sum_univ_two, counterMatrix, hu]
    have hr := Matrix.rank_of_det_ne_zero hd
    rw [Fintype.card_fin] at hr
    exact hr.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem counter_det {K : Type*} [Field K] (a b : K) :
    (counterMatrix a b).det = -a ^ 2 - b ^ 2 := by
  simp [counterMatrix, Matrix.det_fin_two]
  <;> ring

theorem counter_specialization : (counterMatrix (1 : ℚ) 0).rank = 2 := by
  have hd : (counterMatrix (1 : ℚ) 0).det ≠ 0 := by
    norm_num [counter_det]
  simpa using Matrix.rank_of_det_ne_zero hd

end Q484.Rank
