import Q484.Spectral.SweepEvaluate

namespace Q484.Spectral

theorem sweepInitialFactors {Edge : Type} {n : ℕ} [Fintype Edge] [DecidableEq Edge]
    (start stop : Edge → ℕ) (h : ∀ e, start e < stop e)
    (D : Edge → Type) [∀ e, DecidableEq (D e)] [∀ e, Fintype (D e)]
    (V : ∀ i : Fin n, Matrix ((e : nodeOutputs start i) → D e.val)
      ((e : nodeInputs stop i) → D e.val) ℂ)
    (w : ∀ i : Fin 0, nodeDraw stop D (Fin.castLE (Nat.zero_le n) i)) :
    sweepContract (sweepFactors start stop D V 0 (Nat.zero_le n)) w =
      (1 : Matrix (frontierWords start stop D 0) (frontierWords start stop D 0) ℂ) := by
  ext x y
  have read (z : internalWords stop D 0) :
      (fun e : frontier start stop 0 =>
        sweepRead start stop D 0 x z e.val (le_trans e.property.1 (Nat.zero_le 0))) = x := by
    funext e
    rw [sweepRead, dite_eq_right (not_le.mpr e.property.2)]
  rw [Matrix.one_apply]
  unfold sweepContract
  rw [← Equiv.sum_comp (internalWordsZero stop D start h)]
  simp [processedVertices, sweepFactors, read]
  rfl

end Q484.Spectral
