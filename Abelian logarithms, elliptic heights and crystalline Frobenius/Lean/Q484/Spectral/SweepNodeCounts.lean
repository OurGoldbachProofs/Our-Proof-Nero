import Q484.Spectral.SweepOrder
import Q484.Spectral.SweepCounts

namespace Q484.Spectral

variable {r R m n : ℕ} {A : Type} (P : A → FixedPorts r R)

abbrev SweepCheck := Fin (R^3) × (Σ a : A, ↥(reachedChecks R (P a).sites))

variable (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))

def sweepNodeSplit : SweepNode P ≃ SweepCheck P ⊕ Fin m where
  toFun
    | (k, .inl o) => .inr (e.symm (o,k))
    | (k, .inr y) => .inl (k,y)
  invFun
    | .inl (k,y) => (k,.inr y)
    | .inr i => ((e i).2,.inl (e i).1)
  left_inv := by
    rintro ⟨k,o|y⟩
    · simp
    · rfl
  right_inv := by
    rintro (⟨k,y⟩|i)
    · rfl
    · simp

variable {P} (seq : Fin n ≃ SweepNode P)

def sweepNodeSeq : Fin n ≃ SweepCheck P ⊕ Fin m :=
  seq.trans (sweepNodeSplit P e)

theorem sweepNodeSeq_cell (i : Fin n) (k : Fin (R^3)) (o : Fin r → Fin R)
    (h : seq i = (k,.inl o)) :
    sweepNodeSeq e seq i = .inr (e.symm (o,k)) := by
  change sweepNodeSplit P e (seq i) = _
  rw [h]
  rfl

theorem sweepNodeSeq_check (i : Fin n) (k : Fin (R^3)) (a : A)
    (y : ↥(reachedChecks R (P a).sites)) (h : seq i = (k,.inr ⟨a,y⟩)) :
    sweepNodeSeq e seq i = .inl (k,⟨a,y⟩) := by
  change sweepNodeSplit P e (seq i) = _
  rw [h]
  rfl

theorem sweepNodeCounts (s : Finset (Fin m)) :
    (∑ i, sweepSelected s (sweepNodeSeq e seq i)) = s.card ∧
    (∑ i, sweepRemaining s (sweepNodeSeq e seq i)) = m - s.card :=
  ⟨sweepSelected_sum _ s, sweepRemaining_sum _ s⟩

end Q484.Spectral
