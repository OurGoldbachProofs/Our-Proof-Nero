import Q473Plus.Effect.Swap

namespace Q473Plus.Effect.Swap

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

theorem annihilate_block (S : Matrix I I K) (v : I → K) (c : K)
    (hs : S.mulVec (S.mulVec v) = c • v) (n : ℕ)
    (hit : S.mulVec v = 0 ∨ ∃ m : ℕ, 2 ≤ m ∧ m ≤ n ∧ (m : K)^2 * c = 1) :
    (swapPoly S n).mulVec v = 0 := by
  induction n with
  | zero =>
    rcases hit with h | ⟨m, hm, hn, _⟩
    · exact h
    · omega
  | succ n ih =>
    rw [swapPoly]
    split
    · rcases hit with h | ⟨m, hm, hn, _⟩
      · exact h
      · omega
    · rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, smul_smul,
        Matrix.mulVec_sub, Matrix.mulVec_smul]
      by_cases h : ((n + 1 : ℕ) : K)^2 * c = 1
      · rw [h, one_smul, sub_self]
      · have hprev : (swapPoly S n).mulVec v = 0 := by
          apply ih
          rcases hit with h0 | ⟨m, hm, hn, he⟩
          · exact Or.inl h0
          · have hne : m ≠ n + 1 := by
              intro heq
              subst m
              exact h he
            exact Or.inr ⟨m, hm, by omega, he⟩
        rw [hprev, smul_zero, sub_self]

/-- On each standard tensor the two summands are either distinct, or
    exchanging the standard factors twice restores the original tensor. -/
theorem block_identity (S : Matrix I I K) (n : ℕ)
    (blocks : ∀ i : I, S.mulVec (Pi.single i 1) = 0 ∨
      ∃ (j : I) (m : ℕ), 2 ≤ m ∧ m ≤ n ∧ (m : K) ≠ 0 ∧
        S.mulVec (Pi.single i 1) = (m : K)⁻¹ • Pi.single j 1 ∧
        S.mulVec (Pi.single j 1) = (m : K)⁻¹ • Pi.single i 1) :
    swapPoly S n = 0 := by
  have hcol (i : I) : (swapPoly S n).mulVec (Pi.single i 1) = 0 := by
    rcases blocks i with h | ⟨j, m, hm, hn, hne, he, he'⟩
    · exact annihilate_block S _ 0 (by rw [h, Matrix.mulVec_zero, zero_smul]) n (.inl h)
    · refine annihilate_block S _ ((m : K)⁻¹ * (m : K)⁻¹) ?_ n
        (.inr ⟨m, hm, hn, ?_⟩)
      · rw [he, Matrix.mulVec_smul, he', smul_smul]
      · field_simp
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hcol j) i

end Q473Plus.Effect.Swap
