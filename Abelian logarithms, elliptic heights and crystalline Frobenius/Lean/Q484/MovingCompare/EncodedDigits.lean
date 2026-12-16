import Q484.Tensor.PhysicalRange
import Q484.MovingCompare.EncodedCap
import Q484.MovingCompare.EncodedSize

namespace Q484.MovingCompare
open Q484.Smooth Q484.Scales Q484.Tensor Filter

theorem eventual_encoded_digits {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, ∀ n : ℕ,
    let s := gridS k (m i)
    let x := gridY (m i)
    ∃ d : Fin (n*s) × Bool → ℤ → Fin k → ℤ, ∀ a j,
      |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
      (∀ r l, (digitFactor (m i) (d a j r) r l).natAbs ≤ m i) ∧
      j = ∑ r, ∏ l, digitFactor (m i) (d a j r) r l ∧
      ∀ {Ξ : Type} (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ),
        let word := (digitLetters (m i) (d a j)).map (encode a)
        (word.length:ℝ) ≤ ((k*(3*2^k):ℕ):ℝ)*smoothR (m i) ∧
        ∀ z ∈ word, ∃ l, boundedLetter (m i) l ∧ encode a l = z := by
  classical
  filter_upwards [physical_wave_range h hk,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hw hr
  intro n s x
  have chooseOne (a : Fin (n*s) × Bool) (j : ℤ) :
      ∃ v : Fin k → ℤ, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
      (∀ r l, (digitFactor (m i) (v r) r l).natAbs ≤ m i) ∧
        j = ∑ r, ∏ l, digitFactor (m i) (v r) r l := by
    by_cases hj : |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊
    · obtain ⟨_,v,_,hv,he⟩ := hw n a j hj
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hj h').elim⟩
  choose d hd using chooseOne
  refine ⟨d,?_⟩
  intro a j hj
  obtain ⟨hv,he⟩ := hd a j hj
  refine ⟨hv,he,?_⟩
  intro Ξ encode word
  refine ⟨?_,fun _ hz => gridDigitMember encode a _ hv hz⟩
  unfold word
  rw [List.length_map,digitLetters_length]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hr

end Q484.MovingCompare
