import Q484.MovingCompare.WordSize
import Q484.Smooth.GridDigitBound

namespace Q484.MovingCompare
open Q484.Smooth
open scoped NumberField

def encoded_size {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l m k : ℕ} {x W B : ℝ} (Z : Ξ → Matrix X X K)
    (encode : Fin (n*l) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (d : Fin (n*l) × Bool → ℤ → Fin k → ℤ)
    (hd : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
      ∀ r i, (digitFactor m (d a j r) r i).natAbs ≤ m)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (size : ℝ) (hs : 0 ≤ size)
    (hden : ∀ a z, boundedLetter m z → ∀ i j, IdealClears J (Z (encode a z) i j))
    (hall : ∀ a z, boundedLetter m z → ∀ (σ : K →+* ℂ) i j, ‖σ (Z (encode a z) i j)‖ ≤ size)
    (hB : ((Fintype.card X : ℝ) * size + 1)^(k*(3*2^k)) ≤ B)
    (hlog : ((k*(3*2^k):ℕ):ℝ) * normalizedLogNorm J ≤ W * Real.log 2) :
    WordSize (n := n) (l := l) x Z (fun a j => (digitLetters m (d a j)).map (encode a)) W B where
  J := J
  hJ := hJ
  length := k*(3*2^k)
  size := size
  hsize := hs
  hlen := by intros; simp [digitLetters_length]
  hden := by
    intro a j hj z hz
    obtain ⟨t,ht,rfl⟩ := gridDigitMember encode a (d a j) (hd a j hj) hz
    exact hden a t ht
  hall := by
    intro a j hj z hz
    obtain ⟨t,ht,rfl⟩ := gridDigitMember encode a (d a j) (hd a j hj) hz
    exact hall a t ht
  hB := hB
  hJlog := hlog

end Q484.MovingCompare
