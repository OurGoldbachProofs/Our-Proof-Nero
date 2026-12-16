import Q484.Smooth.SelectionPhaseBound

namespace Q484.Upper
open Q484.Smooth Q484.Compression

set_option maxHeartbeats 2500000 in
theorem rightNorm {σ Λ W X : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W] {k N : ℕ} [NeZero N]
    (full : Finset σ) (m J : ℕ) (S : Finset (Finset (Fin k)))
    (q : ↥S → W → (↥full → Λ) → ℂ × (σ → ℂ)) (A B b c B₃ : ℝ) :
    let z := fun s (i : Fin k → Fin N) => signedPhase
      (fun x => ∑ a : ↥S, (∏ j ∈ a.val, x j) • q a) s (fun r => (i r).val)
    let L := J + full.card * (m-1)
    let bound := max 1 (A * ((L : ℝ) * (1 + Fintype.card σ * max 0 B)^L))
    let Y := ((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin N)
    ∀ (C : Matrix X Y ℂ) (D : Matrix Y X ℂ),
    (∀ i j, ‖C i j‖ ≤ b) → (∀ i j, ‖D i j‖ ≤ c) →
    (∀ s i w l, ‖Complex.exp (z s i w l).1‖ ≤ A) →
    (∀ s i w l j, ‖(z s i w l).2 j‖ ≤ B) →
    (Fintype.card Y : ℝ) * ((Fintype.card Y * (b * bound)) * c) ≤ B₃ →
    ∀ a i j, ‖(C * selectionAlphabet N S q (spectatorAction W (labelAction full m J)) a *
      D) i j‖ ≤ B₃ := by
  intro z L bound Y C D hc hd ha hb h a i j
  exact (productEntry_norm_le (productEntry_norm_le hc
    (selectionPhaseBound (N := N) full m J S q A B ha hb a)) hd i j).trans h

end Q484.Upper
