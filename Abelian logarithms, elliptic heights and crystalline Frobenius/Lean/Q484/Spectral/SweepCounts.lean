import Mathlib

namespace Q484.Spectral

variable {Check : Type*} {m n : ℕ}

def sweepSelected (s : Finset (Fin m)) : Check ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr j => if j ∈ s then 1 else 0

def sweepRemaining (s : Finset (Fin m)) : Check ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr j => if j ∈ s then 0 else 1

theorem sweepCounts_cases (s : Finset (Fin m)) (z : Check ⊕ Fin m) :
    (sweepSelected s z = 0 ∧ sweepRemaining s z = 0) ∨
    (sweepSelected s z = 1 ∧ sweepRemaining s z = 0) ∨
    (sweepSelected s z = 0 ∧ sweepRemaining s z = 1) := by
  cases z with
  | inl => exact Or.inl ⟨rfl,rfl⟩
  | inr j => by_cases hj : j ∈ s <;> simp [sweepSelected, sweepRemaining, hj]

theorem sweepSelected_sum (seq : Fin n ≃ Check ⊕ Fin m) (s : Finset (Fin m)) :
    ∑ i, sweepSelected s (seq i) = s.card := by
  letI : Fintype Check := by
    letI := Fintype.ofEquiv (Fin n) seq
    exact Fintype.ofInjective (Sum.inl : Check → Check ⊕ Fin m) (fun _ _ h => Sum.inl.inj h)
  rw [Equiv.sum_comp seq (sweepSelected s), Fintype.sum_sum_type]
  simp [sweepSelected, ← Finset.sum_filter]

theorem sweepRemaining_sum (seq : Fin n ≃ Check ⊕ Fin m) (s : Finset (Fin m)) :
    ∑ i, sweepRemaining s (seq i) = m - s.card := by
  have he : sweepRemaining (Check := Check) s = sweepSelected sᶜ := by
    funext z
    cases z with
    | inl => rfl
    | inr j => by_cases hj : j ∈ s <;> simp [sweepSelected, sweepRemaining, hj]
  rw [he, sweepSelected_sum, Finset.card_compl, Fintype.card_fin]

theorem sweepCounts {R N : ℕ} (seq : Fin n ≃ Check ⊕ Fin (R*N))
    (s : Finset (Fin (R*N))) :
    (∑ i, sweepSelected s (seq i)) = s.card ∧
    (∑ i, sweepRemaining s (seq i)) = R*N - s.card :=
  ⟨sweepSelected_sum seq s, sweepRemaining_sum seq s⟩

end Q484.Spectral
