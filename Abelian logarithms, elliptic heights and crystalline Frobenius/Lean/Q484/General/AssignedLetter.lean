import Q484.Tensor.AssignedBlocks

namespace Q484.General
open Q484.Compression Q484.Tensor Q484.Spectral
variable {X H A I J : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

theorem assigned_letter (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (h : p * i = 1) (M : Matrix X X ℂ) (m : A → Matrix H H ℂ) (r : ℕ)
    (hr : (i * M * p - repeatedBlock I (Matrix.blockDiagonal m)).rank ≤ r) :
    let P := inclusion (assignedEquiv H A I).toEmbedding
    let U := p * P.transpose
    let V := P * i
    U * V = 1 ∧ ∃ C, V * M * U =
      assignedBlocks (repeatedInput I (fun a => m ((Fintype.equivFin A).symm a))) + C ∧
      C.rank ≤ r := by
  intro P U V
  let C := i * M * p - repeatedBlock I (Matrix.blockDiagonal m)
  refine ⟨padded_retraction _ p i h, P * C * P.transpose, ?_,
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr)⟩
  have he := repeatedBlock_assigned_add I m C
  have hc : repeatedBlock I (Matrix.blockDiagonal m) + C = i * M * p := by
    unfold C
    abel
  rw [hc] at he
  simpa only [U,V,P,Matrix.mul_assoc] using he

theorem weighted_letter (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (M : J → Matrix X X ℂ) (m : J → A → Matrix H H ℂ) (r : J → ℕ)
    (w : J → ℂ) (s : Finset J)
    (hr : ∀ j ∈ s, (i * M j * p - repeatedBlock I (Matrix.blockDiagonal (m j))).rank ≤ r j) :
    (i * (∑ j ∈ s, w j • M j) * p -
      repeatedBlock I (Matrix.blockDiagonal (fun a => ∑ j ∈ s, w j • m j a))).rank ≤
        ∑ j ∈ s, r j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : repeatedBlock I (Matrix.blockDiagonal (fun _ : A => (0 : Matrix H H ℂ))) = 0 := by
      ext x y : 1
      simp [repeatedBlock, Matrix.blockDiagonal_apply]
    simp only [Finset.sum_empty, hz, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.rank_zero,
      le_refl]
  | @insert j s hj ih =>
    have hs := ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    let D := i * M j * p - repeatedBlock I (Matrix.blockDiagonal (m j))
    have hd : (w j • D).rank ≤ r j := by
      have hm : (w j • D).rank ≤ D.rank := by
        simpa only [smul_mul_assoc, Matrix.one_mul] using
          Matrix.rank_mul_le_right (w j • (1 : Matrix ((H × A) × I) ((H × A) × I) ℂ)) D
      exact hm.trans (hr j (Finset.mem_insert_self _ _))
    have he : repeatedBlock I (Matrix.blockDiagonal (fun a =>
          ∑ k ∈ insert j s, w k • m k a)) =
        w j • repeatedBlock I (Matrix.blockDiagonal (m j)) +
          repeatedBlock I (Matrix.blockDiagonal (fun a => ∑ k ∈ s, w k • m k a)) := by
      ext x y : 1
      by_cases hu : x.2 = y.2 <;> by_cases ha : x.1.2 = y.1.2 <;>
        simp [repeatedBlock, Matrix.blockDiagonal_apply, hu, ha, Finset.sum_insert hj]
    rw [he, Finset.sum_insert hj, Finset.sum_insert hj, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, add_sub_add_comm, ← smul_sub]
    exact (rankSumBound _ _).trans (Nat.add_le_add hd hs)

end Q484.General

