import Q484.HeightGrid.JetTransport
import Q484.Height.MarkedChoice

namespace Q484.HeightGrid
open Q484.Height Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Filter MvPolynomial
noncomputable section
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem stopped_marked_residual (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (x : MarkParam I J → K)
    (a : MarkIndex I J → ℤ) (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0) (hU : U.det ≠ 0)
    (H : ℕ → ℕ → ℤ) (d : ℕ) (hd : d = Fintype.card (MarkWord I J (2*r)))
    (hH : ∀ᶠ l : ℕ in atTop, ∀ i < d, H l i ≤ (2:ℤ)^l) :
    let w := markNormalized row col e n U v z 0 0
    (∀ j : ℕ → ℕ, (∀ᶠ l in atTop, markStopped r d w (H l) l (j l)) →
      let W := fun l => markedStage r w (H l) (stageError d l) (j l)
      let scale := fun l => stageSize d l (j l)
      (∀ᶠ l in atTop, ∀ u c, ∀ y ∈ W l, tensorAction (2*r) (markMatrix row col e n u c) y ∈ W l) ∧
      ∃ D : ℕ, ∀ᶠ l in atTop, ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧ ∃ L, L ≤ m^D ∧
      Nonempty (TraceData (aeval (projectMarks x) f) (W l) Φ
        (fun _ : Option (MarkParam I J → Fin L) => 1)
        (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a)
        none (((2:ℝ)^(m^4))⁻¹))) →
    ∃ b : ℕ, ∀ M : ℕ, ∃ l ≥ M, Nonempty
      (MarkedResidual row col e n U v z f (aeval (projectMarks x) f) a r Φ b l) := by
  intro w supply
  obtain ⟨j, growth, stop, prev⟩ := choose_marked_sequence r d hd w hU H hH
  obtain ⟨stable, D, jets⟩ := supply j stop
  exact ⟨D+1, residual_of_gridTensor row col r U f a e n v z Φ ha D H
    (stageError d) j _ growth prev stable jets⟩

end
end Q484.HeightGrid
