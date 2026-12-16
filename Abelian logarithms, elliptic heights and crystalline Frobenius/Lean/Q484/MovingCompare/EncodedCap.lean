import Q484.Smooth.GridDigitBound

namespace Q484.MovingCompare
open Q484.Smooth

theorem encoded_cap {m k dim cap pad : ℕ} {R B : ℝ} (hr : 1 ≤ R)
    (hall : ∀ {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ),
      (∀ a ∈ word, (model a:ℝ) * R^31 ≤ dim * B) →
      (∀ a ∈ word, (cost a:ℝ) * R^31 ≤ dim * B) →
      (word.length:ℝ) ≤ (↑(k * (3 * 2^k) : ℕ):ℝ) * R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap)
    {T Ξ : Type} (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (t : T) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m)
    (model cost : Ξ → ℕ)
    (hm : ∀ a, boundedLetter m a → (model (encode t a):ℝ) * R^31 ≤ dim * B)
    (hc : ∀ a, boundedLetter m a → (cost (encode t a):ℝ) * R^31 ≤ dim * B) :
    let word := (digitLetters m d).map (encode t)
    (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap := by
  intro word
  apply hall
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := gridDigitMember encode t d hd hz
    exact hm a ha
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := gridDigitMember encode t d hd hz
    exact hc a ha
  · unfold word
    rw [List.length_map,digitLetters_length]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hr

end Q484.MovingCompare
