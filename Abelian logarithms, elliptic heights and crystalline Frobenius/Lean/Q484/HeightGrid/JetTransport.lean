import Q484.HeightGrid.MarkedJet
import Q484.HeightGrid.NodesFull
import Q484.Height.StageGrid

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter
noncomputable section
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

def fullPoint {L : ℕ} (i : Option (MarkParam I J → Fin L)) : MarkParam I J → ℂ :=
  gridPoint (Sum.elim a (0 : I → ℤ)) i

def gridTensor {L : ℕ} (i : Option (MarkParam I J → Fin L)) : MarkPower I J r :=
  tensorAction (2*r) (samplePeriodMatrix I J U * shearMatrix row col (fullPoint a i))
    (fun w => aeval (fullPoint a i) (markedJet row col (2*r) (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f) w))

theorem gridTensor_eq {L : ℕ} (i : Option (MarkParam I J → Fin L)) :
    gridTensor row col r U f a i =
      markedSample r U (projectMarks (fullPoint a i)) -
        (aeval (projectMarks (fullPoint a i)) f / aeval (fun j => (a j : ℂ)) f) •
          markedSample r U (fun j => (a j : ℂ)) := by
  simp only [gridTensor, markedJet_complex, Rat.cast_intCast, aeval_rename] <;> rfl

theorem gridTensor_trace {fp : K} {L : ℕ} {W : Submodule ℂ (MarkPower I J r)}
    {Φ : MarkPower I J r →L[ℂ] ℂ} {radius : ℝ}
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (T : TraceData fp W Φ (fun _ : Option (MarkParam I J → Fin L) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) :
    Nonempty (TraceData fp W Φ (fun _ : Option (MarkParam I J → Fin L) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (fun i => markedSample r U (projectMarks (fullPoint a i)))
      none radius) := by
  refine ⟨T.transport _ _ _ _ id ?_⟩
  intro i
  have hz : gridTensor row col r U f a (none : Option (MarkParam I J → Fin L)) = 0 := by
    rw [gridTensor_eq]
    change markedSample r U (fun j => (a j : ℂ)) - (aeval (fun j => (a j : ℂ)) f / aeval (fun j => (a j : ℂ)) f) • markedSample r U (fun j => (a j : ℂ)) = 0
    rw [div_self ha, one_smul, sub_self]
  rw [transformedSample, transformedSample, hz, smul_zero, sub_zero, one_smul, one_smul]
  exact gridTensor_eq row col r U f a i

theorem residual_of_gridTensor {fp : K} (e n : ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (Φ : MarkPower I J r →L[ℂ] ℂ) (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    (D : ℕ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ) (j scale : ℕ → ℕ)
    (growth : Tendsto scale atTop atTop)
    (bounds : ∀ᶠ l : ℕ in atTop, ∀ i < j l,
      H l i ≤ ((2^((scale l)^4) : ℕ) : ℤ) ∧ ε l i ≤ ((2:ℝ)^(2*(scale l)^5))⁻¹)
    (stable : ∀ᶠ l : ℕ in atTop, ∀ u c,
      ∀ x ∈ markedStage r (markNormalized row col e n U v z 0 0) (H l) (ε l) (j l),
        tensorAction (2*r) (markMatrix row col e n u c) x ∈
          markedStage r (markNormalized row col e n U v z 0 0) (H l) (ε l) (j l))
    (jets : ∀ᶠ l in atTop, ∃ m, scale l ≤ m ∧ m ≤ 2*scale l ∧ ∃ L, L ≤ m^D ∧
      Nonempty (TraceData fp
        (markedStage r (markNormalized row col e n U v z 0 0) (H l) (ε l) (j l))
        Φ (fun _ : Option (MarkParam I J → Fin L) => 1)
        (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a)
        none (((2:ℝ)^(m^4))⁻¹))) :
    ∀ M : ℕ, ∃ l ≥ M, Nonempty (MarkedResidual row col e n U v z f fp a r Φ (D+1) l) := by
  refine residual_of_stages row col e n U v z f fp a r Φ (D+1) H ε j scale growth bounds stable ?_
  refine grid_arithmetic_eventually a scale D growth ?_
  filter_upwards [jets] with l hl
  obtain ⟨m, hm, hu, L, hL, ⟨T⟩⟩ := hl
  exact ⟨m, hm, hu, L, hL, grid_trace_project a L (gridTensor_trace row col r U f a ha T)⟩

end
end Q484.HeightGrid


