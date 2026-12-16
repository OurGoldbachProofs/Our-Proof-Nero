import Q484.Spectral.SweepVertexStage

namespace Q484.Spectral
noncomputable section
variable {κ Check : Type} [Fintype κ] [DecidableEq κ] {n m : ℕ} {ε : ℝ}

def sweepIndex (seq : Fin n ≃ Check ⊕ Fin m) (i : ℕ)
    (s : Finset (Fin m)) : ℕ :=
  if h : i < n then sweepSelected s (seq ⟨i,h⟩) else 0

def sweepOtherIndex (seq : Fin n ≃ Check ⊕ Fin m) (i : ℕ)
    (s : Finset (Fin m)) : ℕ :=
  if h : i < n then sweepRemaining s (seq ⟨i,h⟩) else 0

def maskedRun (F : ℕ → Type) [∀ i, Fintype (F i)] (e : F 0 ≃ κ)
    (seq : Fin n ≃ Check ⊕ Fin m)
    (stages : ∀ i : Fin n, SweepStage (Finset (Fin m)) (F i.val) (F (i.val+1))
      ε (fun s => sweepSelected s (seq i)) (fun s => sweepRemaining s (seq i))) :
    SweepExecution κ (Finset (Fin m)) (F n) ε Finset.card (fun s => m - s.card) := by
  have ha : (fun s => ∑ i ∈ Finset.range n, sweepIndex seq i s) = Finset.card := by
    funext s
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [sweepIndex] using sweepSelected_sum seq s
  have hb : (fun s => ∑ i ∈ Finset.range n, sweepOtherIndex seq i s) =
      (fun s => m - s.card) := by
    funext s
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [sweepOtherIndex] using sweepRemaining_sum seq s
  have st : ∀ i, i < n → SweepStage (Finset (Fin m)) (F i) (F (i+1)) ε
      (sweepIndex seq i) (sweepOtherIndex seq i) := by
    intro i hi
    unfold sweepIndex sweepOtherIndex
    simp only [dif_pos hi]
    exact stages ⟨i,hi⟩
  have X := sweepRun F e (sweepIndex seq) (sweepOtherIndex seq) n st n le_rfl
  rw [ha,hb] at X
  exact X

end
end Q484.Spectral

