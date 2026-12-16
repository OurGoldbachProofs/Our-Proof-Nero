import Q484.Smooth.WordLocal

namespace Q484.Smooth

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {m k : ℕ}

theorem letterWitness (τ : K →+* ℂ)
    (P : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ)
    (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K) (r : ℕ) (δ : ℝ)
    (h : ∀ l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z l).map τ = P l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) :
    ∃ L E : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ,
      (∀ l, boundedLetter m l → (Z l).map τ = P l + L l + E l) ∧
      (∀ l, boundedLetter m l → ∀ i j, ‖E l i j‖ ≤ δ) ∧
      ∀ d : Fin k → ℤ,
        ((digitLetters m d).map fun l => (L l).rank).sum ≤ k * (3 * 2^k) * r := by
  classical
  have hall : ∀ l, ∃ L E : Matrix I I ℂ, L.rank ≤ r ∧
      (boundedLetter m l → (Z l).map τ = P l + L + E ∧ ∀ i j, ‖E i j‖ ≤ δ) := by
    intro l
    by_cases hl : boundedLetter m l
    · obtain ⟨L,E,he,hr,hE⟩ := h l hl
      exact ⟨L,E,hr,fun _ => ⟨he,hE⟩⟩
    · exact ⟨0,0,by simp,fun h' => (hl h').elim⟩
  choose L E hr he using hall
  refine ⟨L,E,fun l hl => (he l hl).1,fun l hl => (he l hl).2,?_⟩
  intro d
  rw [← digitLetters_length m d]
  generalize digitLetters m d = w
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ r]
    exact Nat.add_le_add (hr l) ih

end Q484.Smooth
