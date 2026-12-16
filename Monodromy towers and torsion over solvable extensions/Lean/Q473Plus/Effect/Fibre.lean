import Mathlib

namespace Q473Plus.Effect

/-- The bound on the exceptional base and the first n projected fibres. -/
def projectionBound (base : ℕ) (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | n + 1 => max (projectionBound base M n) (M n)

theorem projectionBound_base (base : ℕ) (M : ℕ → ℕ) (n : ℕ) :
    base ≤ projectionBound base M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans ih (le_max_left _ _)

theorem projectionBound_step (base : ℕ) (M : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    M i ≤ projectionBound base M n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

/-- Tuples are stored in reverse order. The geometric fibres can be infinite.
    Only the finite sample of rational points is used in this argument. -/
theorem fibrePower_count {α : Type*} (sample : Finset α)
    (openTuple : List α → Prop) (base n : ℕ) (M : ℕ → ℕ)
    (closedBase : ¬ openTuple [] → sample.card ≤ base)
    (properFibre : ∀ xs : List α, xs.length < n → openTuple xs →
      ∃ bad : Finset α, bad.card ≤ M xs.length ∧
        ∀ x ∈ sample, ¬ openTuple (x :: xs) → x ∈ bad)
    (exceptional : ∀ xs : List α, xs.length = n →
      (∀ x ∈ xs, x ∈ sample) → ¬ openTuple xs) :
    sample.card ≤ projectionBound base M n := by
  by_contra! hlarge
  have extend : ∀ i ≤ n, ∃ xs : List α, xs.length = i ∧
      (∀ x ∈ xs, x ∈ sample) ∧ openTuple xs := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨[], rfl, by simp, ?_⟩
      by_contra h
      exact (not_le.mpr hlarge) ((closedBase h).trans (projectionBound_base base M n))
    | succ i ih =>
      intro hi
      obtain ⟨xs, hlen, hmem, hopen⟩ := ih (by omega)
      have hlt : xs.length < n := by omega
      obtain ⟨bad, hcard, hbad⟩ := properFibre xs hlt hopen
      have hex : ∃ x ∈ sample, openTuple (x :: xs) := by
        by_contra! h
        have hsub : sample ⊆ bad := fun x hx => hbad x hx (h x hx)
        exact (not_le.mpr hlarge) ((Finset.card_le_card hsub).trans
          (hcard.trans (projectionBound_step base M hlt)))
      obtain ⟨x, hx, hnew⟩ := hex
      refine ⟨x :: xs, by simp [hlen], ?_, hnew⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hmem y hy
  obtain ⟨xs, hlen, hmem, hopen⟩ := extend n le_rfl
  exact exceptional xs hlen hmem hopen

end Q473Plus.Effect
