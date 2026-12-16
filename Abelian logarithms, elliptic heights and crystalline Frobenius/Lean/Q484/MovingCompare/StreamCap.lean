import Q484.Smooth.GridDigitBound

namespace Q484.MovingCompare
open Q484.Smooth

theorem stream_cap {m k dim cap pad : ℕ} {R B : ℝ} (hr : 1 ≤ R)
    (hall : ∀ {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ),
      (∀ a ∈ word, (model a:ℝ) * R^31 ≤ dim * B) →
      (∀ a ∈ word, (cost a:ℝ) * R^31 ≤ dim * B) →
      (word.length:ℝ) ≤ (↑(k * (3 * 2^k) : ℕ):ℝ) * R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap)
    {T Ξ : Type} (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : T → ℤ → List Ξ)
    (hl : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (ha : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a)
    (model cost : Ξ → ℕ)
    (hm : ∀ t a, boundedLetter m a → (model (encode t a):ℝ) * R^31 ≤ dim * B)
    (hc : ∀ t a, boundedLetter m a → (cost (encode t a):ℝ) * R^31 ≤ dim * B) :
    ∀ t u, ((digits t u).map model).sum ≤ cap ∧
      ((if (digits t u).isEmpty then pad else 0) + ((digits t u).map cost).sum) ≤ cap := by
  intro t u
  apply hall
  · intro z hz
    obtain ⟨a, h, rfl⟩ := ha t u z hz
    exact hm t a h
  · intro z hz
    obtain ⟨a, h, rfl⟩ := ha t u z hz
    exact hc t a h
  · exact (Nat.cast_le.mpr (hl t u)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr)

end Q484.MovingCompare
