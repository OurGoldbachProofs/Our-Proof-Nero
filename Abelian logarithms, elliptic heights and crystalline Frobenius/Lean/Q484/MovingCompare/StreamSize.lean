import Q484.MovingCompare.EncodedSize

namespace Q484.MovingCompare
open Q484.Smooth
open scoped NumberField

def stream_size {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l m k : ℕ} {x W B : ℝ} (Z : Ξ → Matrix X X K)
    (encode : Fin (n*l) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (digits : Fin (n*l) × Bool → ℤ → List Ξ)
    (hl : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (ha : ∀ t u, ∀ a ∈ digits t u, ∃ z, boundedLetter m z ∧ encode t z = a)
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (size : ℝ) (hs : 0 ≤ size)
    (hden : ∀ a z, boundedLetter m z → ∀ i j, IdealClears J (Z (encode a z) i j))
    (hall : ∀ a z, boundedLetter m z → ∀ (σ : K →+* ℂ) i j, ‖σ (Z (encode a z) i j)‖ ≤ size)
    (hB : ((Fintype.card X : ℝ) * size + 1)^(k*(3*2^k)) ≤ B)
    (hlog : ((k*(3*2^k):ℕ):ℝ) * normalizedLogNorm J ≤ W * Real.log 2) :
    WordSize (n := n) (l := l) x Z digits W B where
  J := J
  hJ := hJ
  length := k*(3*2^k)
  size := size
  hsize := hs
  hlen := fun t u _ => hl t u
  hden := by
    intro t u _ a h
    obtain ⟨z,hz,rfl⟩ := ha t u a h
    exact hden t z hz
  hall := by
    intro t u _ a h
    obtain ⟨z,hz,rfl⟩ := ha t u a h
    exact hall t z hz
  hB := hB
  hJlog := hlog

end Q484.MovingCompare
