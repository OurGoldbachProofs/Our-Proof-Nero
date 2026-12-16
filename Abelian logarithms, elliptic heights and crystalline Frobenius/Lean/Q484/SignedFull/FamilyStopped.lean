import Q484.Signed.CMResidual
import Q484.HeightGrid.Stopped

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Filter MvPolynomial

variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem family_residuals_of_stopped (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (x : MarkParam I J → K) (hU : U.det ≠ 0)
    (supply : ∀ f : MvPolynomial (MarkIndex I J) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
        let Φ := continuousRationalFunctional ℂ c
        (∀ y, Φ (markedSample r U y) = U.det ^ r * aeval y f) →
        let d := Fintype.card (MarkWord I J (2*r))
        let w := markNormalized row col e n U v z 0 0
        ∃ H : ℕ → ℕ → ℤ, (∀ᶠ l : ℕ in atTop, ∀ i < d, H l i ≤ (2:ℤ)^l) ∧
        ∀ j : ℕ → ℕ, (∀ᶠ l in atTop, markStopped r d w (H l) l (j l)) →
          let W := fun l => markedStage r w (H l) (stageError d l) (j l)
          let scale := fun l => stageSize d l (j l)
          (∀ᶠ l in atTop, ∀ u b, ∀ y ∈ W l, tensorAction (2*r) (markMatrix row col e n u b) y ∈ W l) ∧
          ∃ D : ℕ, ∀ᶠ l in atTop, ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧ ∃ L, L ≤ m^D ∧
          Nonempty (TraceData (aeval (projectMarks x) f) (W l) Φ
            (fun _ : Option (MarkParam I J → Fin L) => 1)
            (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a)
            none (((2:ℝ)^(m^4))⁻¹))) :
    CMResiduals row col e n U v z (projectMarks x) := by
  intro f hf hz a ha r c hc
  obtain ⟨H,hH,jets⟩ := supply f hf hz a ha r c hc
  exact stopped_marked_residual row col e n U v z f x a r
    (continuousRationalFunctional ℂ c) ha hU H _ rfl hH jets

end Q484.Signed
