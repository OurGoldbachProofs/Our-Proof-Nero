import Q484.Criterion.ReceivingGoal
namespace Q484.Criterion
open Q484.Readout Q484.Stopping Q484.Main MvPolynomial
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def scalarProbe (V : Type) [Fintype V] [DecidableEq V] :
    PowerSpace V 1 →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (fun _ => Sum.inl ())

theorem scalarProbe_zero {n : ℕ} (i : Option (V → Fin n)) :
    scalarProbe V (gridJet 1 0 0 0 0 i) = 0 := by
  have hrow : ∀ j : Letter V, periodDiagonal (0 : ℂ) (0 : Matrix V V ℂ) (.inl ()) j = 0 := by
    intro j
    simp [periodDiagonal, LinearMap.toMatrix'_apply, blockColumns, blockCoordinates]
    rfl
  have h : ∀ (A : Matrix (Letter V) (Letter V) ℂ) (v : PowerSpace V 1),
      scalarProbe V (tensorAction 1 (periodDiagonal 0 0 * A) v) = 0 := by
    intro A v
    change (∑ y : Fin 1 → Letter V, (∏ j : Fin 1,
      (periodDiagonal 0 (0 : Matrix V V ℂ) * A) (.inl ()) (y j)) * v y) = 0
    simp [Matrix.mul_apply, hrow]
  exact h _ _

theorem scalar_obstruction {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (D : TraceData (aeval (0 : V → ℚ) (0 : MvPolynomial V ℚ))
      (equationSpace ℂ ∅) (scalarProbe V)
      (fun _ : Option (V → Fin n) => 1)
      (fun i => aeval (gridPoint 0 i) (0 : MvPolynomial V ℚ)) (gridJet 1 0 0 0 0) none r) :
    False := by
  apply D.exclude (by simp)
  · refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have h : (fun _ => (1 : ℂ)) ∈ equationSpace ℂ ∅ ⊓
        LinearMap.ker (scalarProbe V).toLinearMap := by
      rw [he]
      simp [equationSpace_iff]
    have hx := h.2
    exact one_ne_zero (show (1 : ℂ) = 0 from hx)
  · intro i
    refine ⟨transformedSample (fun _ => 1) (fun j => aeval (gridPoint 0 j)
        (0 : MvPolynomial V ℚ)) (gridJet 1 0 0 0 0) none i, ⟨?_, ?_⟩, ?_⟩
    · simp [equationSpace_iff]
    · change scalarProbe V (transformedSample (fun _ => 1) (fun j => aeval (gridPoint 0 j)
        (0 : MvPolynomial V ℚ)) (gridJet 1 0 0 0 0) none i) = 0
      simp [transformedSample, scalarProbe_zero]
    · simpa using hr

end Q484.Criterion
