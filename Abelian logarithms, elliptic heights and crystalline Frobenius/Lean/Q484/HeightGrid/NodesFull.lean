import Q484.HeightGrid.NodesStage

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Criterion MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem grid_trace_project {K : Type} [Field K] {fp : K} {r : ℕ}
    {W : Submodule ℂ (MarkPower I J r)} {Φ : MarkPower I J r →L[ℂ] ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {f : MvPolynomial (MarkIndex I J) ℚ} {radius : ℝ}
    (a : MarkIndex I J → ℤ) (L : ℕ)
    (h : Nonempty (TraceData fp W Φ (fun _ : Option (MarkIndex I J ⊕ I → Fin L) => 1)
      (fun i => aeval (fun y => gridPoint (Sum.elim a (0 : I → ℤ)) i (.inl y)) f)
      (fun i => markedSample r U (fun y => gridPoint (Sum.elim a (0 : I → ℤ)) i (.inl y)))
      none radius)) :
    Nonempty (TraceData fp W Φ (fun _ : Option (MarkIndex I J → Fin L) => 1)
      (fun i => aeval (gridPoint a i) f) (fun i => markedSample r U (gridPoint a i)) none radius) := by
  obtain ⟨T⟩ := h
  refine ⟨T.transport _ _ _ none (Option.map (fun x t => x (.inl t))) ?_⟩
  intro i
  cases i <;> rfl

end Q484.HeightGrid
