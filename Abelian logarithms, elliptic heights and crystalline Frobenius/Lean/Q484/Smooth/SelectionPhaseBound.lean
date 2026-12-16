import Q484.Smooth.SelectionNorm
import Q484.Smooth.PhaseBound

namespace Q484.Smooth
open Q484.Compression

set_option maxHeartbeats 1900000 in
theorem selectionPhaseBound {σ Λ W : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq Λ] [DecidableEq W] {k N : ℕ} [NeZero N]
    (full : Finset σ) (m J : ℕ) (S : Finset (Finset (Fin k)))
    (q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ)) (A B : ℝ) :
    let z := fun s (i : Fin k → Fin N) => signedPhase
      (fun x => ∑ c : ↥S, (∏ j ∈ c.val, x j) • q c) s (fun r => (i r).val)
    let L := J + full.card * (m-1)
    let bound := max 1 (A * ((L : ℝ) * (1 + Fintype.card σ * max 0 B)^L))
    (∀ s i w l, ‖Complex.exp (z s i w l).1‖ ≤ A) →
    (∀ s i w l j, ‖(z s i w l).2 j‖ ≤ B) →
    ∀ a i j, ‖selectionAlphabet N S q (spectatorAction W (labelAction full m J)) a i j‖ ≤ bound := by
  intro z L bound ha hb
  refine blockAlphabetBound (fun s i => spectatorAction W (labelAction full m J) (z s i))
    (le_max_left _ _) ?_
  have h0 : 0 ≤ bound := zero_le_one.trans (le_max_left _ _)
  intro s i
  refine diagonalEntryBound h0 _ ?_
  intro w
  refine diagonalEntryBound h0 _ ?_
  intro l a b
  exact (phaseAction_bound full m J (z s i w l) (ha s i w l) (hb s i w l) a b).trans
    (le_max_right _ _)

end Q484.Smooth
