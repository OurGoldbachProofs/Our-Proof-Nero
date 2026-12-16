import Q484.Smooth.GlobalResidueOption
import Q484.Stopping.TargetGridKey

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {β κ W : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    {N d k m : ℕ} [NeZero N]
local notation "P" => ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
local notation "F" => collapsedFull P (Fin k → β)

def globalLabelValue (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥F × κ)
    (r : ↥F) (l : Multiplicative S) (p : Fin m) : ZMod N :=
  if (coord p).1 = r then l.toAdd.val (coord p).2 else 0

def globalLabelRest (w : P → ZMod N) (a : Fin k → Option (β × Fin d)) : ℂ :=
  if ha : ¬ ∀ i, ∃ p, a i = some p then
    -(2 * (Real.pi : ℂ) * Complex.I *
      (w ⟨optionSelection a, optionSelection_proper a ha⟩).val / N) else 0

theorem globalLabelCoefficient (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N))
    (coord : Fin m ≃ ↥F × κ) (H : ↥F → Fin m → ℂ)
    (rest : ((P → ZMod N) × W) → (Fin k → Option (β × Fin d)) →
      (↥F → Multiplicative S) → ℂ × ((P ⊕ (Fin k → β)) → ℂ))
    (hr : ∀ w a l, (rest w a l).1 = globalLabelRest w.1 a)
    (l₀ : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) :
      Set ((Fin k → Fin d) → ZMod N)))) (w : W) (a : Fin k → Option (β × Fin d)) :
    (gridCoefficient F (targetGridEmbedding e coord) (globalLabelValue S coord) H rest
      ((targetGridLabels e S β l₀).2,w) a (targetGridLabels e S β l₀).1).1 =
      -(2 * (Real.pi : ℂ) * Complex.I * (l₀.val (optionSelection a)).val / N) := by
  unfold gridCoefficient
  by_cases h : ∃ p, targetGridEmbedding e coord p = a
  · obtain ⟨p,rfl⟩ := h
    rw [(targetGridEmbedding e coord).injective.extend_apply]
    dsimp only
    rw [Finset.sum_eq_single (coord p).1]
    · have hs : optionSelection (targetGridEmbedding e coord p) =
          (fullPair (fun i => (targetGridKey e coord p i).1)
            (fun i => (targetGridKey e coord p i).2)).val :=
        optionSelection_fullPair (targetGridKey e coord p)
      rw [hs, ← targetGridKey_label e S coord l₀ p]
      simp [globalLabelValue]
    · intro r _ hne
      simp [globalLabelValue, Ne.symm hne]
    · simp
  · rw [Function.extend_apply' _ _ _ h, hr]
    have ha : ¬ ∀ i, ∃ p, a i = some p := by
      intro hh
      choose p hp using hh
      obtain ⟨j,rfl⟩ := (targetGridKey e coord).surjective p
      exact h ⟨j,funext fun i => (hp i).symm⟩
    rw [globalLabelRest, dif_pos ha, optionSelection_label e S l₀ a ha]

end
end Q484.Smooth
