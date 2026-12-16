import Q484.Smooth.WordLocal

namespace Q484.Smooth

variable {R K T Ξ I : Type*} [CommRing R] [Field K] [Algebra R K]
    [Fintype I] [DecidableEq I] {J : Ideal R} {L m k : ℕ} {B : ℝ}

theorem gridDigitBound (Window : T → ℤ → Prop) (digits : T → ℤ → List Ξ)
    (Z : Ξ → Matrix I I K)
    (hlen : ∀ t u, Window t u → (digits t u).length ≤ L)
    (hz : ∀ t u, Window t u → ∀ l ∈ digits t u, ∀ i j, IdealClears J (Z l i j))
    (hb : 0 ≤ B)
    (hs : ∀ t u, Window t u → ∀ l ∈ digits t u, ∀ (τ : K →+* ℂ) i j, ‖τ (Z l i j)‖ ≤ B)
    (t : T) (u : ℤ) (hu : Window t u) :
    (∀ i j, IdealClears (J ^ L) (((digits t u).map Z).prod i j)) ∧
    ∀ (τ : K →+* ℂ) i j, ‖τ (((digits t u).map Z).prod i j)‖ ≤
      ((Fintype.card I : ℝ) * B + 1)^L :=
  wordLocal Z (digits t u) (hlen t u hu) (hz t u hu) hb (hs t u hu)

theorem gridDigitMember (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (t : T) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m)
    {l : Ξ} (hl : l ∈ (digitLetters m d).map (encode t)) :
    ∃ a, boundedLetter m a ∧ encode t a = l := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  exact ⟨a, digitLetters_bounded d hd a ha, rfl⟩

theorem gridDigitEncodedBound (Window : T → ℤ → Prop) (d : T → ℤ → Fin k → ℤ)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ) (Z : Ξ → Matrix I I K)
    (hd : ∀ t u, Window t u → ∀ j i, (digitFactor m (d t u j) j i).natAbs ≤ m)
    (hz : ∀ t l, boundedLetter m l → ∀ i j, IdealClears J (Z (encode t l) i j))
    (hb : 0 ≤ B)
    (hs : ∀ t l, boundedLetter m l → ∀ (τ : K →+* ℂ) i j, ‖τ (Z (encode t l) i j)‖ ≤ B)
    (t : T) (u : ℤ) (hu : Window t u) :
    let digits := (digitLetters m (d t u)).map (encode t)
    (∀ i j, IdealClears (J ^ (k * (3 * 2^k))) ((digits.map Z).prod i j)) ∧
    ∀ (τ : K →+* ℂ) i j, ‖τ ((digits.map Z).prod i j)‖ ≤
      ((Fintype.card I : ℝ) * B + 1)^(k * (3 * 2^k)) := by
  refine gridDigitBound Window (fun a b => (digitLetters m (d a b)).map (encode a))
    Z ?_ ?_ hb ?_ t u hu
  · intro a b _
    simp [digitLetters_length]
  · intro a b h l hl
    obtain ⟨c, hc, rfl⟩ := gridDigitMember encode a (d a b) (hd a b h) hl
    exact hz a c hc
  · intro a b h l hl
    obtain ⟨c, hc, rfl⟩ := gridDigitMember encode a (d a b) (hd a b h) hl
    exact hs a c hc

end Q484.Smooth

