import Q484.Smooth.GlobalDirectionKey
import Q484.Smooth.GlobalLabelCoefficient

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {β κ W : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {N d k m : ℕ} [NeZero N]
variable (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N))

def globalDirectionValue (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) × κ) (r : ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β))) (i : Fin m) : ℂ :=
  if (coord i).1 = r then globalFullTransform M h (e.symm (coord i).2) else 0

def globalBothRest (w : (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) → ZMod N) × W) (a : Fin k → Option (β × Fin d))
    (_ : ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) → Multiplicative S) : ℂ × ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) → ℂ) :=
  (globalLabelRest w.1 a, -globalDirectionOption (fun r : Fin k × β => M r.1)
    (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) a)

theorem globalBothCoefficient (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) × κ)
    (l₀ : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) :
      Set ((Fin k → Fin d) → ZMod N)))) (w : W) (a : Fin k → Option (β × Fin d)) :
    gridCoefficient (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) (targetGridEmbedding e coord) (globalLabelValue S coord)
      (globalDirectionValue M h e coord) (globalBothRest M h S)
      ((targetGridLabels e S β l₀).2,w) a (targetGridLabels e S β l₀).1 =
    (-(2 * (Real.pi : ℂ) * Complex.I * (l₀.val (optionSelection a)).val / N),
      -globalDirectionOption (fun r : Fin k × β => M r.1)
        (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) a) := by
  refine Prod.ext (globalLabelCoefficient e S coord _ (globalBothRest M h S)
    (fun _ _ _ => rfl) l₀ w a) ?_
  unfold gridCoefficient
  by_cases ha : ∃ i, targetGridEmbedding e coord i = a
  · obtain ⟨i,rfl⟩ := ha
    rw [(targetGridEmbedding e coord).injective.extend_apply]
    funext j
    have hk := globalDirectionOption_key M h 1 e coord i j
    rw [one_smul, one_mul] at hk
    simp only [Pi.neg_apply, hk]
    by_cases hj : j = (coord i).1.val
    · subst j
      simp [globalDirectionValue, (coord i).1.property]
    · by_cases hm : j ∈ (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β))
      · have hn : (coord i).1 ≠ (⟨j,hm⟩ : ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β))) :=
          fun he => hj (congrArg Subtype.val he.symm)
        simp [globalDirectionValue, hm, hn, hj]
      · simp [hm, hj]
  · rw [Function.extend_apply' _ _ _ ha]
    rfl

end
end Q484.Smooth

