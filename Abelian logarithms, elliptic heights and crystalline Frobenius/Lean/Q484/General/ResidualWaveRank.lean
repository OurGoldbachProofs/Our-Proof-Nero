import Q484.General.EmbeddingRank
import Q484.Local.WholeRank

namespace Q484.General
open Q484.Local Q484.Tensor Q484.Smooth

theorem residual_wave_rank {F K X : Type} [Field F] [Field K] [Fintype X] [DecidableEq X]
    {m s : ℕ} {y : ℝ} {n rows unused liftRank : ℕ}
    (σ : F →+* K) (π : Equiv.Perm X)
    (Z : waveDomain m s y → Matrix X X F)
    (original sample : waveDomain m s y → Matrix X X K)
    (correction : Matrix X X F)
    (lift : Fin (m*s) × Bool → ℤ → Matrix X X F)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices y → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊)
    (hunused : ∀ q, ((Z q).map σ - original q).rank ≤ unused)
    (hn : 0 < n)
    (hcorrection : (1 - correction).rank * n ≤ 2 * rows * Fintype.card X)
    (hlocalCost : unused * n + 2 * rows * Fintype.card X ≤ liftRank * n)
    (hliftRank : ∀ q : waveDomain m s y, ((lift q.1.1 q.1.2).map σ).rank ≤
      ((Z q).map σ - original q + sample q * (1 - (waveShear π correction).map σ)).rank) :
    ∀ τ : F →+* ℂ, ∀ t j, j ∈ waveIndices y → ((lift t (u t j)).map τ).rank ≤ liftRank := by
  intro τ t j hj
  let q : waveDomain m s y := ⟨(t, u t j), hu t j hj⟩
  refine (embedding_rank_le σ τ (lift t (u t j))).trans ((hliftRank q).trans ?_)
  refine (whole_error_rank σ π (Z q) correction (original q) (sample q)).trans ?_
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.add_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_right n (hunused q)) hcorrection).trans hlocalCost

end Q484.General
