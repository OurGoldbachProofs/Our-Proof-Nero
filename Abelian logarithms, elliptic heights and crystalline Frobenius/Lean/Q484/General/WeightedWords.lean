import Q484.General.AssignedLetter
import Q484.Compression.OrbitWordRank

namespace Q484.General
open Q484.Compression Q484.Tensor Q484.Spectral

theorem weighted_words {X H A I Ξ Ω J : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ) (hpi : p * i = 1)
    (u₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix H H ℂ) (cost : Ξ → ℕ)
    (hr : ∀ v : List Ξ, (i * (v.map u₀).prod * p -
      repeatedBlock I (Matrix.blockDiagonal (fun a => (v.map fun l => M l a).prod))).rank ≤
      (if v.isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
        (v.map cost).sum)
    (f : Ω → J → Ξ) (w : Ω → J → ℂ) (S : Finset J) (word : List Ω) :
    (i * (word.map fun l => ∑ j ∈ S, w l j • u₀ (f l j)).prod * p -
      repeatedBlock I (Matrix.blockDiagonal (fun a =>
        (word.map fun l => ∑ j ∈ S, w l j • M (f l j) a).prod))).rank ≤
      (if word.isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
        (word.map fun l => ∑ j ∈ S, cost (f l j)).sum := by
  refine orbit_word_rank i p hpi (fun l => ∑ j ∈ S, w l j • u₀ (f l j))
    (fun l a => ∑ j ∈ S, w l j • M (f l j) a) (fun l => ∑ j ∈ S, cost (f l j)) ?_ word
  intro l
  refine weighted_letter i p (fun j => u₀ (f l j)) (fun j => M (f l j))
    (fun j => cost (f l j)) (w l) S ?_
  intro j _
  simpa using hr [f l j]

end Q484.General
