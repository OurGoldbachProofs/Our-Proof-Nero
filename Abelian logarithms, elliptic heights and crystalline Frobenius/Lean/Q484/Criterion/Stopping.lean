import Mathlib

namespace Q484.Criterion

open Module

/-- Finite descent in the proof of Lemma stopping (line 1214).
Only the terminal space needs to be nonzero. -/
theorem first_stopping_index {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : ℕ → Submodule K V) (u : ℕ)
    (initial : finrank K (W 0) ≤ u)
    (desc : ∀ i < u, W (i + 1) ≤ W i) (last : W u ≠ ⊥) :
    ∃ j < u, W (j + 1) = W j ∧ (∀ i < j, W (i + 1) < W i) ∧
      finrank K (W j) ≤ u - j := by
  have bound : ∀ n ≤ u, (∀ i < n, W (i + 1) < W i) →
      finrank K (W n) + n ≤ u := by
    intro n
    induction n with
    | zero => exact fun _ _ => by simpa using initial
    | succ n ih =>
      intro hn strict
      have prev := ih (by omega) (fun i hi => strict i (by omega))
      have drop := Submodule.finrank_lt_finrank_of_lt (strict n (by omega))
      omega
  have exists_eq : ∃ j < u, W (j + 1) = W j := by
    by_contra! h
    have low := bound u le_rfl (fun i hi => lt_of_le_of_ne (desc i hi) (h i hi))
    have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr last)
    omega
  classical
  let j := Nat.find exists_eq
  have spec : j < u ∧ W (j + 1) = W j := Nat.find_spec exists_eq
  have strict : ∀ i < j, W (i + 1) < W i := by
    intro i hi
    have hu := hi.trans spec.1
    exact lt_of_le_of_ne (desc i hu) (fun e => Nat.find_min exists_eq hi ⟨hu, e⟩)
  have dim := bound j spec.1.le strict
  exact ⟨j, spec.1, spec.2, strict, by omega⟩

end Q484.Criterion
