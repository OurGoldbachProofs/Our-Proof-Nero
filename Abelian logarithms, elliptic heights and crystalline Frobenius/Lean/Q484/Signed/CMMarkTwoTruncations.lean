import Q484.Signed.CMMarkSingleTruncated
import Q484.Signed.CMMarkJetError

namespace Q484.Signed
variable {X K : Type} [NormedField K] [IsUltrametricDist K]
    {rank : X → ℕ} {A B δ : ℝ} {D T U : Matrix X X K}

theorem CMJetError.compare (h : CMJetError rank A B δ U D)
    (g : CMJetError rank A B δ U T) :
    CMJetError rank A B δ D T := by
  refine ⟨h.right,g.right,?_⟩
  have hn : CMJetBound rank (A*δ) B (D-U) := by
    constructor
    · intro i j hij
      simp [Matrix.sub_apply,h.right.zero i j hij,h.left.zero i j hij]
    · intro i j
      rw [Matrix.sub_apply,norm_sub_rev]
      exact h.diff.bound i j
  have he : D-T = D-U+(U-T) := by abel
  rw [he]
  exact hn.add g.diff

theorem CMJetError.uniform_bound (h : CMJetError rank A B δ D T)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {J : ℕ} (hj : ∀ i, rank i ≤ J) (i j : X) :
    ‖D i j - T i j‖ ≤ A*B^J*δ := by
  refine (h.error i j).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB
    ((Nat.sub_le _ _).trans (hj i))) hA

theorem cm_mark_two_truncations [Fintype X] [DecidableEq X]
    (L C Ehat : Matrix X X K)
    (h : CMJetError rank A B δ U D) (g : CMJetError rank A B δ U T)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {J : ℕ} (hj : ∀ i, rank i ≤ J)
    {ε cost : ℝ} (hc : 1 ≤ cost) (hb : A*B^J*δ*cost ≤ ε)
    (he : ∀ i j, ‖(L - U + D * (1 - C)) i j - Ehat i j‖ ≤ ε)
    (hC : ∀ i j, ‖C i j‖ ≤ cost)
    (i j : X) : ‖L i j - (T * C + Ehat) i j‖ ≤ ε := by
  have hn : 0 ≤ A * B^J * δ :=
    mul_nonneg (mul_nonneg hA (pow_nonneg (zero_le_one.trans hB) _)) hδ
  exact cm_mark_single_truncated L U D T C Ehat hn (zero_le_one.trans hc) hb
    (fun i j => (h.uniform_bound hA hB hδ hj i j).trans
      ((le_mul_of_one_le_right hn hc).trans hb)) he
    ((h.compare g).uniform_bound hA hB hδ hj) hC i j

end Q484.Signed
