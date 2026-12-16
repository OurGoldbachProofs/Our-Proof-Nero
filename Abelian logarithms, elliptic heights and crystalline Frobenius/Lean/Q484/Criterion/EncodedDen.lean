import Q484.Smooth.WordLocal

namespace Q484.Criterion
open Q484.Smooth

/-- Apply the two word estimates on the support of each sampled word.
There is no condition on the matrices at unused codes. -/
theorem encodedDen {R K I Ξ : Type} [CommRing R] [Field K] [Algebra R K]
    [Fintype I] [DecidableEq I] {n s k m len : ℕ}
    (J : Ideal R) (C : ℝ) (hC : 0 ≤ C)
    (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (n*s) × Bool → ℤ → List Ξ)
    (hlen : ∀ t u, (digits t u).length ≤ len)
    (hmem : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a)
    (hden : ∀ t l, boundedLetter m l → ∀ i j, IdealClears J (Z (encode t l) i j))
    (hsize : ∀ t l, boundedLetter m l → ∀ τ : K →+* ℂ, ∀ i j,
      ‖τ (Z (encode t l) i j)‖ ≤ C) :
    (∀ t u i j, IdealClears (J ^ len) (((digits t u).map Z).prod i j)) ∧
    (∀ t u (τ : K →+* ℂ) i j, ‖τ (((digits t u).map Z).prod i j)‖ ≤
      ((Fintype.card I : ℝ) * C + 1)^len) := by
  have aux (t : Fin (n*s) × Bool) (u : ℤ) :
      (∀ i j, IdealClears (J ^ len) (((digits t u).map Z).prod i j)) ∧
      (∀ (τ : K →+* ℂ) i j, ‖τ (((digits t u).map Z).prod i j)‖ ≤
        ((Fintype.card I : ℝ) * C + 1)^len) := by
    let A := fun a : {a // a ∈ digits t u} => Z a.val
    have he : (digits t u).attach.map A = (digits t u).map Z := by
      simp [A]
    have hl : (digits t u).attach.length ≤ len := by simpa using hlen t u
    rw [← he]
    constructor
    · refine wordDen A ?_ _ hl
      intro a
      obtain ⟨l, hb, heq⟩ := hmem t u a.val a.property
      unfold A
      rw [← heq]
      exact hden t l hb
    · intro τ
      refine wordSize A τ hC ?_ _ hl
      intro a
      obtain ⟨l, hb, heq⟩ := hmem t u a.val a.property
      unfold A
      rw [← heq]
      exact hsize t l hb τ
  exact ⟨fun t u => (aux t u).1, fun t u => (aux t u).2⟩

end Q484.Criterion
