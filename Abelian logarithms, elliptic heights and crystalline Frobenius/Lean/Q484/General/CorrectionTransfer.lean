import Q484.Compression.KronRank
import Q484.Local.SharedWave
namespace Q484.General
open Q484.Compression Q484.Local
variable {X F : Type} [Fintype X] [DecidableEq X] [Field F]

theorem correction_transfer (π : Equiv.Perm X) (τ : F →+* ℂ) (corr : Matrix X X F) :
    ((waveShear π corr).map τ - 1).rank ≤ (1 - corr).rank := by
  obtain ⟨U,V,h⟩ := factor_through_rank (1 - corr)
  have he : (waveShear π corr).map τ - 1 = (-(U.map τ) * V.map τ).submatrix π π := by
    have hm : (1 - corr).map τ = U.map τ * V.map τ := by
      refine (congrArg (fun A : Matrix X X F => A.map τ) h).trans ?_
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    rw [Matrix.neg_mul, ← hm]
    ext i j : 1
    simp only [waveShear, Matrix.sub_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, Matrix.neg_apply, map_sub, neg_sub]
    split <;> simp
  rw [he, Matrix.rank_submatrix]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa only [Fintype.card_fin] using (-(U.map τ)).rank_le_card_width)

theorem correction_budget (π : Equiv.Perm X) (τ : F →+* ℂ) (corr : Matrix X X F)
    {n rows r r₁ : ℕ} (hn : 0 < n)
    (hc : (1 - corr).rank * n ≤ 2 * rows * Fintype.card X)
    (hsize : r * n + 2 * rows * Fintype.card X ≤ r₁ * n) :
    r + ((waveShear π corr).map τ - 1).rank ≤ r₁ := by
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.add_mul]
  exact (Nat.add_le_add_left ((Nat.mul_le_mul_right n (correction_transfer π τ corr)).trans hc)
    _).trans hsize
end Q484.General
