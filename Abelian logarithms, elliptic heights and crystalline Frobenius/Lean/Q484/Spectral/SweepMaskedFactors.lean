import Q484.Spectral.SweepPrefix
import Q484.Spectral.SweepMaskedRun

namespace Q484.Spectral
noncomputable section
variable {Edge Check : Type} [Fintype Edge] [DecidableEq Edge] {n m : ℕ}
  (start stop : Edge → ℕ) (h : ∀ e, start e < stop e)
  (D : Edge → Type) [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] [∀ e, Nonempty (D e)]
  (seq : Fin n ≃ Check ⊕ Fin m)
  (Y E : ∀ i : Fin n, Matrix ((e : nodeOutputs start i) → D e.val)
    ((e : nodeInputs stop i) → D e.val) ℂ)

include h in
set_option maxHeartbeats 1000000 in
theorem sweepMaskedFactors (ε : ℝ)
    (hy : ∀ i, signedSweepColumns (Y i))
    (he : ∀ i j, seq i = .inr j →
      Real.sqrt (frobeniusSq (E i)) / Real.sqrt (frobeniusSq (Y i)) = ε) :
    SweepRealizes ε Finset.card (fun s => m - s.card)
      (fun s => sweepContract (sweepFactors start stop D
        (fun i => sweepMaskedVertex (seq i) (Y i) (E i) s) n le_rfl)) := by
  let V := fun (s : Finset (Fin m)) (i : Fin n) => sweepMaskedVertex (seq i) (Y i) (E i) s
  let S := fun i : Fin n => sweepVertexStage (seq i) (Y i) (E i)
    (frontierWordsBefore start stop h i D).symm (frontierWordsAfter start stop h i D)
    ε (hy i) (he i)
  have ha : (fun s => ∑ i ∈ Finset.range n, sweepIndex seq i s) = Finset.card := by
    funext s
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [sweepIndex] using sweepSelected_sum seq s
  have hb : (fun s => ∑ i ∈ Finset.range n, sweepOtherIndex seq i s) =
      (fun s => m - s.card) := by
    funext s
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [sweepOtherIndex] using sweepRemaining_sum seq s
  have result := sweepPrefixRealizes start stop h D V ε (sweepIndex seq) (sweepOtherIndex seq)
    (fun i s => by
      simp only [sweepIndex, sweepOtherIndex, dite_eq_left i.isLt]
      exact (S i).kind s)
    (fun i s => by
      simp only [sweepIndex, sweepOtherIndex, dite_eq_left i.isLt]
      exact (S i).bound s) n le_rfl
  rw [ha,hb] at result
  exact result

end
end Q484.Spectral
