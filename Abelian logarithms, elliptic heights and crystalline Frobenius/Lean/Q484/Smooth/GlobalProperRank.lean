import Q484.Smooth.GlobalNormalize
import Q484.Smooth.GlobalChangeBound
import Q484.Smooth.GlobalProper
import Q484.Smooth.GlobalFull

namespace Q484.Smooth
open Q484.Compression Matrix MvPolynomial

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] {d : ℕ}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

theorem globalProper_phase (M : α → Matrix (Fin d) (Fin d) ℂ)
    (h : (α → Fin d) → ℂ) (r : α × β → Fin d → ℂ) (n : ℕ) (w : ℕ → ℂ) :
    let S := allSelections α (β × Fin d)
    let full := fullSelectionIndices α (β × Fin d)
    let B := globalProper (α → β) (fun t : α × β => M t.1)
    let E := expandMatrix full (fullDirectionMatrix β h)
    let E' := expandMatrix full (fullDirectionMatrix β (globalFullTransform M h))
    aeval (linearFormSub B) (phaseCoupling n w (phase S (rowForm E')
      (fun i => r (i.1,i.2.1) i.2.2))) =
    phaseCoupling n w (phase S (rowForm E)
      (fun i => (M i.1 *ᵥ r (i.1,i.2.1)) i.2.2)) := by
  intro S full B E E'
  let A := fun t : α × β => M t.1
  have hpf (i : ↥(fullᶜ)) (j : ↥full) : globalChange A i.val j.val = 0 :=
    globalChange_zero A _ _ fun he => (Finset.mem_compl.mp i.property) (he.mpr j.property)
  have hfp (i : ↥full) (j : ↥(fullᶜ)) : globalChange A i.val j.val = 0 :=
    globalChange_zero A _ _ fun he => (Finset.mem_compl.mp j.property) (he.mp i.property)
  have hz := global_phase_normalize S full (fullDirectionMatrix β h) (globalChange A) hpf hfp
    (fun i => r (i.1,i.2.1) i.2.2)
  rw [globalChange_full β M h] at hz
  have he : aeval (linearFormSub B) (phase S (rowForm E') (fun i => r (i.1,i.2.1) i.2.2)) =
      phase S (rowForm E) (fun i => (M i.1 *ᵥ r (i.1,i.2.1)) i.2.2) :=
    hz.trans (phase_globalChange A E r).symm
  simp only [phaseCoupling, map_sum, map_mul, map_pow, aeval_C, he]
  rfl

theorem globalProper_rank (M D : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D t * M t = 1) (h : (α → Fin d) → ℂ)
    (r : α × β → Fin d → ℂ) (n : ℕ) (w : ℕ → ℂ) (m L : ℕ)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β))ᶜ).card) :
    let S := allSelections α (β × Fin d)
    let full := fullSelectionIndices α (β × Fin d)
    let F := collapsedFull ↥(fullᶜ) (α → β)
    let C := retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => M t.1)))
    let R := retainedMatrix F m L (subEnd (globalProper (α → β) (fun t : α × β => D t.1)))
    let E := expandMatrix full (fullDirectionMatrix β h)
    let E' := expandMatrix full (fullDirectionMatrix β (globalFullTransform M h))
    let T := retainedMatrix F m L (polyMul (phaseCoupling n w (phase S (rowForm E)
      (fun i => (M i.1 *ᵥ r (i.1,i.2.1)) i.2.2))))
    let T' := retainedMatrix F m L (polyMul (phaseCoupling n w (phase S (rowForm E')
      (fun i => r (i.1,i.2.1) i.2.2))))
    C * R = 1 ∧ R * C = 1 ∧ L * (T - C * T' * R).rank ≤
      (Fᶜ).card * (F.card * (m-1)) * Fintype.card (RetainedBox F m L) := by
  intro S full F C R E E' T T'
  let A := fun t : α × β => M t.1
  let B := fun t : α × β => D t.1
  have hab : globalProper (α → β) A * globalProper (α → β) B = 1 := by
    rw [globalProper_inverse (α → β) A B (fun t => hDM t.1)]
    ext i j : 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hh := retained_conjugation F m L (globalProper (α → β) A) (globalProper (α → β) B)
    (globalProper_fixed (α → β) A) (globalProper_fixed (α → β) B)
    (mul_eq_one_comm.mp hab) hab
    (phaseCoupling n w (phase S (rowForm E') (fun i => r (i.1,i.2.1) i.2.2))) hd
  dsimp only at hh
  rw [globalProper_phase M h r n w] at hh
  exact hh

end Q484.Smooth
