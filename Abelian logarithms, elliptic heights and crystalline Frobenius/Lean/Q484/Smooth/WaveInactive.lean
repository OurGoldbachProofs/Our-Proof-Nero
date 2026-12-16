import Q484.Smooth.WaveExpand
import Q484.Compression.Projection

namespace Q484.Smooth
open Q484.Compression

private theorem waveEntryBound {X Z : Type*} [Fintype X] [Fintype Z]
    (B : Matrix X Z ℂ) : ∀ i k, ‖B i k‖ ≤ ∑ x, ∑ z, ‖B x z‖ := by
  intro i k
  exact (Finset.single_le_sum (f := fun z => ‖B i z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun x => ∑ z, ‖B x z‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem waveInactive {m N s : ℕ} [NeZero N] {Y F : Fin m → Type*}
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (f : ∀ j, Fin N ↪ F j) (A : ∀ j, Matrix (Y j) (F j) ℂ)
    (D : ∀ j, Matrix (F j) (Y j) ℂ)
    (t : Fin (m*s) × Bool) (u : ℤ) (j : Fin m) (hj : j ≠ gridActive t)
    (hDA : D j * A j = 1) (hAD : A j * D j = 1) :
    (waveTerm f A D t u j - 1).rank = Fintype.card (Y j) - N := by
  have hp : waveRight f D j * waveLeft f A j = 1 :=
    (conditionedStation_basis N (f j) (A j) (D j) hDA hAD
      (waveEntryBound (A j)) (waveEntryBound (D j))).1
  rw [waveTerm, if_neg hj, rank_projection_sub_one _ _ hp, Fintype.card_fin]

end Q484.Smooth
