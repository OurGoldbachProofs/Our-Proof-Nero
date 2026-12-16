import Q484.Local.WholeRank

namespace Q484.General
open Q484.Local Q484.Tensor MvPolynomial

variable {K F X V : Type} [Field K] [Field F] [Fintype X] [DecidableEq X]

theorem node_factor_rank (ρ : K →+* F) (y : V → K)
    (raw : Matrix X X (MvPolynomial V K)) (corr lift : Matrix X X K) :
    (((raw * corr.map C + lift.map C).map (eval y)).map ρ -
      (raw.map (eval y)).map ρ).rank ≤ (1 - corr).rank + lift.rank := by
  have he : (raw * corr.map C + lift.map C).map (eval y) =
      raw.map (eval y) * corr + lift := by
    ext i j
    simp [Matrix.mul_apply, map_sum]
  rw [he]
  have hd (A : Matrix X X K) : (A * corr + lift).map ρ - A.map ρ =
      ((-A) * (1 - corr) + lift).map ρ := by
    rw [neg_mul, mul_sub, mul_one]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      map_add, map_neg, map_sub]
    abel
  rw [hd]
  exact (wave_rank_scalar ρ _).trans ((rankSumBound _ _).trans
    (Nat.add_le_add (Matrix.rank_mul_le_right _ _) le_rfl))

theorem node_factor_rank_shear (ρ : K →+* F) (y : V → K) (π : Equiv.Perm X)
    (raw : Matrix X X (MvPolynomial V K)) (corr lift : Matrix X X K) :
    ((((waveShear π raw * (waveShear π corr).map C + lift.map C).map (eval y)).map ρ) -
      ((waveShear π raw).map (eval y)).map ρ).rank ≤ (1 - corr).rank + lift.rank := by
  have he : 1 - waveShear π corr = (1 - corr).submatrix π π := by
    ext i j
    simp [waveShear, Matrix.one_apply]
  refine (node_factor_rank ρ y (waveShear π raw) (waveShear π corr) lift).trans ?_
  rw [he, Matrix.rank_submatrix]

end Q484.General
