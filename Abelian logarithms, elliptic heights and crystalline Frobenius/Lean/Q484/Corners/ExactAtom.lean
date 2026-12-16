import Q484.Criterion.AtomCharacters
namespace Q484.Corners
open Q484.Compression Q484.Corners Q484.Smooth Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

theorem exact_atom {α β γ L : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    {N n₀ : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N))
    (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ) (label : L ≃ ↥Λ) (eγ : (α → γ) ≃ Fin n₀) :
    ∀ (r : α × (β × γ) → ℤ) (h : (α → γ) → ℂ),
    let S := allSelections α (β × γ)
    let P := ↥((fullSelectionIndices α (β × γ))ᶜ)
    let F := collapsedFull P (α → β)
    let e := collapsedEquiv P (α → β)
    let δ := fun (a : ↥S) (j : ↥F) (i : Fin n₀) => fullDelta ℤ a (e j) (eγ.symm i)
    let c := fun a : ↥S => Complex.log (ZMod.stdAddChar
      (∑ q : P, properDelta (ZMod N) a q * p q))
    let A := gridLabelA F (fun _ t i => (label t).val (eγ.symm i))
    let t := fun j : ↥F => label.symm (l (e j))
    let B := gridLabelB F (fun _ i => h (eγ.symm i))
    let proper := fun a : ↥S => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
    let z := (∑ a, (productWeight r a : ℂ) • atomPhase F A B (δ a) (proper a) (c a)) t
    Complex.exp z.1 = ZMod.stdAddChar (∑ q : ↥S,
        (∏ j ∈ q.val, (r j : ZMod N)) * joinAllowed β Λ p l q) ∧
      phaseLinear z.2 = phase S
        (rowForm (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)))
        (fun i => (r i : ℂ)) := by
  intro r h S P F e δ c A t B proper z
  obtain ⟨hc,ha⟩ := Q484.Criterion.atomCharacters Λ p l label eγ
  refine local_atom r h Λ p l A B δ proper c t (fun _ _ => rfl) ?_ hc ha
  intro a f
  change (∑ i, (δ a (e.symm f) i : ℂ) * h (eγ.symm i)) =
    ∑ g, fullDelta ℂ a f g * h g
  rw [← eγ.sum_comp (fun i => (δ a (e.symm f) i : ℂ) * h (eγ.symm i))]
  simp [δ, fullDelta, apply_ite]

end Q484.Corners
