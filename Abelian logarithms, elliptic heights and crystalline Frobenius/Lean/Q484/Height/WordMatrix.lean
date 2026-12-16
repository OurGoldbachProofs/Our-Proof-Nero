import Q484.Height.MOneImage

namespace Q484.Height
open Q484.Crystal Matrix

variable {I Γ K : Type} [Field K] [Group Γ] [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (e n : K) (hn : n ≠ 0) (ρ : Γ →* Equiv.Perm (MOneCoords I K))

include hn

/-- Single-layer action in the rescaled coordinates of the marked matrix. -/
theorem word_matrix_action (γ : Γ) (u : I → K × K) (c : PairIndex I → K)
    (h : ∀ y, withPureCopies ρ γ y = heisenberg e n u c y)
    (x : Col I (PairIndex I) → K) :
    markRescale n (withPureCopies ρ γ (unscaleMark n x)) =
      (markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
        e n u c).mulVec x := by
  rw [h, heisenberg, mark_rescale_action _ _ e n hn, rescale_unscale n hn,
    markFieldMatrix_mulVec]

theorem word_matrix_eq (γ : Γ) (u : I → K × K) (c : PairIndex I → K)
    (h : ∀ y, withPureCopies ρ γ y = heisenberg e n u c y) :
    transportedMarkMatrix n ρ γ =
      markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
        e n u c := by
  ext i j
  rw [transportedMarkMatrix, Matrix.of_apply, word_matrix_action e n hn ρ γ u c h,
    Matrix.mulVec_single_one]
  rfl

theorem word_matrix_image
    (lifts : ∀ (u : I → K × K) (c : PairIndex I → K), ∃ γ : Γ,
      ∀ y, withPureCopies ρ γ y = heisenberg e n u c y)
    (u : I → K × K) (c : PairIndex I → K) :
    ∃ γ : Γ, transportedMarkMatrix n ρ γ =
      markFieldMatrix (fun p : PairIndex I => p.val.1) (fun p => p.val.2)
        e n u c := by
  obtain ⟨γ, h⟩ := lifts u c
  exact ⟨γ, word_matrix_eq e n hn ρ γ u c h⟩

end Q484.Height
