import Q484.Smooth.GlobalProperRank
import Q484.Compression.JetBlock

namespace Q484.Smooth
open Q484.Compression Matrix MvPolynomial

variable {α β I : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Fintype I] [DecidableEq I] {d : ℕ}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6500000

theorem globalProper_blocks (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ)
    (r : I → α × β → Fin d → ℂ) (n : ℕ) (w : I → ℕ → ℂ) (m L : ℕ)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β))ᶜ).card) :
    let S := allSelections α (β × Fin d)
    let full := fullSelectionIndices α (β × Fin d)
    let F := collapsedFull ↥(fullᶜ) (α → β)
    let C := retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1)))
    let R := retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1)))
    let P := Matrix.blockDiagonal (fun _ : I => C)
    let Q := Matrix.blockDiagonal (fun _ : I => R)
    let E := expandMatrix full (fullDirectionMatrix β h)
    let E' := expandMatrix full (fullDirectionMatrix β (globalFullTransform M h))
    let T := fun x : I => retainedMatrix F m L (polyMul (phaseCoupling n (w x) (phase S (rowForm E)
      (fun i => (M i.1 *ᵥ r x (i.1,i.2.1)) i.2.2))))
    let T' := fun x : I => retainedMatrix F m L (polyMul (phaseCoupling n (w x) (phase S (rowForm E')
      (fun i => r x (i.1,i.2.1) i.2.2))))
    P * Q = 1 ∧ Q * P = 1 ∧
    L * (Matrix.blockDiagonal T - P * Matrix.blockDiagonal T' * Q).rank ≤
      (Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L × I) := by
  intro S full F C R P Q E E' T T'
  have ha := globalProper_rank M D hDM h (0 : α × β → Fin d → ℂ) n 0 m L hd
  have hc : C * R = 1 := ha.1
  have hr : R * C = 1 := ha.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold P Q
    rw [← Matrix.blockDiagonal_mul]
    simp only [hc]
    exact Matrix.blockDiagonal_one
  · unfold P Q
    rw [← Matrix.blockDiagonal_mul]
    simp only [hr]
    exact Matrix.blockDiagonal_one
  · unfold P Q
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    refine (Nat.mul_le_mul_left L (rank_blockDiagonal_sub_le _ _)).trans ?_
    rw [Finset.mul_sum]
    have hbound (x : I) : L * (T x - C * T' x * R).rank ≤
        (Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L) :=
      (globalProper_rank M D hDM h (r x) n (w x) m L hd).2.2
    refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hbound x)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
    exact le_of_eq (by ring)

end Q484.Smooth
