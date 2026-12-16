import Q484.Local.SumGrid
import Q484.Local.PartitionRank
import Q484.Local.ReindexCorrection

namespace Q484.Local

variable {I G D F : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype D] [DecidableEq D] [Field F] {t : G → ℕ} {c : ℕ}

theorem group_correction_rank (idx : I ≃ Σ g, Fin (t g) × D)
    (U : ∀ g, Matrix (Fin c) (Fin (t g)) F) :
    (1 - sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g))).rank ≤
      ∑ _g : G, c * Fintype.card D := by
  let L := fun g : G => rowTensor D (rowVandermonde (rowNode (s := t g) F) c)
  let R := fun g : G => rowTensor D (U g)
  have he : 1 - sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g)) =
      permutedBlockLoss (H := fun _ : G => Fin c × D) idx idx L R := by
    ext i j
    obtain ⟨⟨g,x⟩, rfl⟩ := idx.symm.surjective i
    obtain ⟨⟨h,y⟩, rfl⟩ := idx.symm.surjective j
    rw [Matrix.sub_apply]
    by_cases hgh : g = h
    · subst h
      rw [sumGrid_diag]
      unfold permutedBlockLoss
      rw [Matrix.of_apply, idx.apply_symm_apply, idx.apply_symm_apply]
      simp [L, R, reindexedCorrection, Matrix.one_apply,
        Matrix.sub_apply, ← rowTensor_mul]
    · rw [sumGrid_offdiag idx _ hgh]
      have hne : idx.symm ⟨g,x⟩ ≠ idx.symm ⟨h,y⟩ :=
        fun heq => hgh (congrArg Sigma.fst (idx.symm.injective heq))
      simp [permutedBlockLoss, Matrix.one_apply, hne, Ne.symm hgh]
  rw [he]
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (permutedBlockLoss_rank (H := fun _ : G => Fin c × D) idx idx L R)

end Q484.Local
