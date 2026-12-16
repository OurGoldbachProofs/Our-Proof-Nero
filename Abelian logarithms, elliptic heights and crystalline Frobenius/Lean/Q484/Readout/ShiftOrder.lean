import Q484.Smooth.GlobalShiftLetter

namespace Q484.Readout
open Q484.Arch Q484.Smooth

theorem shiftOrder {I L Y : Type} [Field L] [Fintype I] [DecidableEq I]
    [Fintype Y] {d : ℕ} {S : Finset (Fin d → ℕ)}
    (e : Y ≃ I × ↥S) (τ : L →+* ℂ) (U : Matrix (I × ↥S) (I × ↥S) L)
    (b : I → (Fin d → ℕ) → ℂ) {r : ℕ} {ε : ℝ}
    (h : ∃ M E : Matrix (I × ↥S) (I × ↥S) ℂ,
      U.map τ = shiftedJet S (Equiv.refl _) 1 b + M + E ∧
      M.rank ≤ r ∧ ∀ y x, ‖E y x‖ ≤ ε) :
    ∃ M E : Matrix Y Y ℂ,
      (U.submatrix e e).map τ = shiftedJet S e 1 b + M + E ∧
      M.rank ≤ r ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  obtain ⟨M,E,he,hr,hε⟩ := h
  refine ⟨M.submatrix e e, E.submatrix e e, ?_,
    (Matrix.rank_submatrix_le _ e e).trans hr, fun y x => hε (e y) (e x)⟩
  exact congrArg (fun A => A.submatrix e e) he

end Q484.Readout
