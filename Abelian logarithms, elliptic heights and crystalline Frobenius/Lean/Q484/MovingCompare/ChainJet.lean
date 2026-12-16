import Q484.MovingCompare.ChainRoundSplit
import Q484.Tensor.AssignedBlocks

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Tensor
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {s d : ℕ} {S : Type}

def JetRound (model : Entry s d → ℂ) (label : (Fin s → Fin 2) → ℕ → S)
    (A ρ : ℕ) (I H : Type) [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (B D C E : ℝ) : Prop :=
  ∃ c : S → Fin A → Matrix H H ℂ,
  ∃ P : S → Matrix (RoundState A I H) (Fin ρ) ℂ,
  ∃ Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ,
  ∃ X : Matrix (EndIndex s d) (RoundState A I H) ℂ,
  ∃ Y : Matrix (RoundState A I H) (EndIndex s d) ℂ,
  (∀ a i x y, ‖c a i x y‖ ≤ E) ∧
  (∀ a i j, ‖P a i j‖ ≤ 1) ∧
  (∀ a i j, ‖Q a i j‖ ≤ (Fintype.card (RoundState A I H) : ℝ) * C) ∧
  (∀ i j, ‖X i j‖ ≤ B) ∧ (∀ i j, ‖Y i j‖ ≤ D) ∧
  (∀ a i j, ‖(assignedBlocks (repeatedInput I (c a)) + P a * Q a) i j‖ ≤ E + C) ∧
  model = roundChain (fun w j => assignedBlocks (repeatedInput I (c (label w j))) +
    P (label w j) * Q (label w j)) X Y

variable {A I H : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H]

theorem jetRound_of_repeated [Nonempty I] {ρ : ℕ}
    (M : S → A → Matrix H H ℂ)
    (Z : S → Matrix ((H × A) × I) ((H × A) × I) ℂ)
    (word : (Fin s → Fin 2) → List S)
    (left : Matrix (ChainEnd s d) ((H × A) × I) ℂ)
    (right : Matrix ((H × A) × I) (ChainEnd s d) ℂ)
    (label : (Fin s → Fin 2) → ℕ → S)
    (hw : ∀ w, word w = (List.range s).reverse.map (label w))
    {B D C E : ℝ} (hl : ∀ i j, ‖left i j‖ ≤ B) (hr : ∀ i j, ‖right i j‖ ≤ D)
    (hc : 0 ≤ C) (hz : ∀ a i j, ‖Z a i j‖ ≤ C)
    (hρ : ∀ a, (Z a).rank ≤ ρ) :
    let main := fun a => repeatedBlock I (Matrix.blockDiagonal (M a))
    (∀ a i j, ‖main a i j‖ ≤ E) →
    JetRound (orbitSlice (fun a => main a + Z a) word left right)
      label (Fintype.card A) ρ I H B D C E := by
  intro main hmain
  let e := assignedEquiv H A I
  let c := fun a (j : Fin (Fintype.card A)) => M a ((Fintype.equivFin A).symm j)
  have hm (a) : (main a).submatrix e.symm e.symm = assignedBlocks (repeatedInput I (c a)) := by
    have h := repeatedBlock_assigned I (M a)
    change _ = assignedBlocks (repeatedInput I (c a)) at h
    rw [← h]
    ext i j : 1
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective j
    rw [Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact (inclusion_conjugate_entry e.toEmbedding (main a) x y).symm
  obtain ⟨P,Q,hp,hq,hX,hY,hF,hT⟩ := chainRoundSplit e main Z word left right label hw c
    hm hl hr hc hz hρ hmain
  refine ⟨c,P,Q,_,_,?_,hp,hq,hX,hY,hF,hT⟩
  intro a i x y
  let u : I := Classical.choice inferInstance
  have he := hmain a (e.symm (i,u,x)) (e.symm (i,u,y))
  change ‖(main a).submatrix e.symm e.symm (i,u,x) (i,u,y)‖ ≤ E at he
  rw [hm] at he
  rw [assignedBlocks, Matrix.of_apply, if_pos rfl, repeatedInput] at he
  change ‖(1 : Matrix I I ℂ) u u * c a i x y‖ ≤ E at he
  simpa using he

end Q484.MovingCompare

