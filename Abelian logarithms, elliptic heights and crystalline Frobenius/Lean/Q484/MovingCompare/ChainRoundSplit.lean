import Q484.MovingCompare.ChainToRound
import Q484.MovingCompare.RoundSplit

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral

set_option maxHeartbeats 3000000 in
theorem chainRoundSplit {s d A ρ : ℕ} {I H X S : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] [Fintype X] [DecidableEq X]
    (e : X ≃ RoundState A I H) (main correction : S → Matrix X X ℂ)
    (word : (Fin s → Fin 2) → List S)
    (left : Matrix (ChainEnd s d) X ℂ) (right : Matrix X (ChainEnd s d) ℂ)
    (label : (Fin s → Fin 2) → ℕ → S)
    (hw : ∀ w, word w = (List.range s).reverse.map (label w))
    (c : S → Fin A → Matrix H H ℂ)
    (hm : ∀ a, (main a).submatrix e.symm e.symm = assignedBlocks (repeatedInput I (c a)))
    {B D C E : ℝ} (hl : ∀ i j, ‖left i j‖ ≤ B) (hr : ∀ i j, ‖right i j‖ ≤ D)
    (hc : 0 ≤ C) (hz : ∀ a i j, ‖correction a i j‖ ≤ C)
    (hρ : ∀ a, (correction a).rank ≤ ρ) (hmain : ∀ a i j, ‖main a i j‖ ≤ E) :
    let L := left.submatrix id e.symm
    let R := right.submatrix e.symm id
    ∃ P : S → Matrix (RoundState A I H) (Fin ρ) ℂ,
    ∃ Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ,
    (∀ a i j, ‖P a i j‖ ≤ 1) ∧
    (∀ a i j, ‖Q a i j‖ ≤ (Fintype.card (RoundState A I H) : ℝ) * C) ∧
    (∀ i j, ‖L i j‖ ≤ B) ∧ (∀ i j, ‖R i j‖ ≤ D) ∧
    (∀ a i j, ‖(assignedBlocks (repeatedInput I (c a)) + P a * Q a) i j‖ ≤ E + C) ∧
    orbitSlice (fun a => main a + correction a) word left right =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label w j))) +
        P (label w j) * Q (label w j)) L R := by
  classical
  intro L R
  choose P Q he hp hq using fun a => roundSplit ((correction a).submatrix e.symm e.symm)
    ((Matrix.rank_submatrix_le _ _ _).trans (hρ a)) C hc
    (fun i j => hz a (e.symm i) (e.symm j))
  obtain ⟨hL,hR,ht⟩ := chainToRound e main correction word left right label hw c P Q hm he hl hr
  refine ⟨P,Q,hp,hq,hL,hR,?_,ht⟩
  intro a i j
  rw [← hm a, ← he a, Matrix.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hmain a _ _) (hz a _ _))

end Q484.MovingCompare
