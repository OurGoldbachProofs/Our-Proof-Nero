import Q484.Corners.LabelEquiv
import Q484.Corners.Scalar
import Q484.Compression.DirectionPair

noncomputable section
namespace Q484.Corners
open Q484.Compression
set_option synthInstance.maxSize 2048

private theorem sum_parts {X M : Type*} [Fintype X] [DecidableEq X]
    [AddCommMonoid M] (s : Finset X) (F : X → M) :
    (∑ x, F x) = (∑ x : ↥(sᶜ), F x.val) + ∑ x : ↥s, F x.val := by
  have h (t : Finset X) : (∑ x : ↥t, F x.val) = ∑ x ∈ t, F x := by
    refine Finset.sum_bij (fun x _ => x.val) (fun x _ => x.property)
      (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨⟨x,hx⟩, Finset.mem_univ _, rfl⟩
  rw [h, h, add_comm, Finset.sum_add_sum_compl]

variable {α β γ I : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {N : ℕ} [NeZero N]
    (Λ : Set ((α → γ) → ZMod N))
    (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ)

theorem joinAllowed_sum (r : α × (β × γ) → ZMod N) :
    (∑ c : ↥(allSelections α (β × γ)), (∏ j ∈ c.val, r j) * joinAllowed β Λ p l c) =
      (∑ c : ↥((fullSelectionIndices α (β × γ))ᶜ), (∏ j ∈ c.val.val, r j) * p c) +
      ∑ f : α → β, ∑ g : α → γ, (∏ t, r (t,f t,g t)) * (l f).val g := by
  rw [sum_parts (fullSelectionIndices α (β × γ))]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [joinAllowed, dif_neg (Finset.mem_compl.mp c.property)]
  · let F := fun u : (α → β) × (α → γ) =>
      (∏ t, r (t,u.1 t,u.2 t)) * (l u.1).val u.2
    trans ∑ u, F u
    · apply Fintype.sum_equiv (fullPairEquiv α β γ)
      intro q
      rw [fullPairEquiv_prod, joinAllowed, dif_pos q.property]
      rfl
    · exact Fintype.sum_prod_type F

theorem scalarWeights_joinAllowed (χ : I → ZMod N → ℕ → ℂ)
    (r : I → α × (β × γ) → ZMod N) (i : I) :
    scalarWeights (allSelections α (β × γ)) (allowedLabels β Λ) χ r
      ((allowedLabelEquiv β Λ).symm (p,l), i) =
    χ i ((∑ c : ↥((fullSelectionIndices α (β × γ))ᶜ), (∏ j ∈ c.val.val, r i j) * p c) +
      ∑ f : α → β, ∑ g : α → γ, (∏ t, r i (t,f t,g t)) * (l f).val g) := by
  exact congrArg (χ i) (joinAllowed_sum Λ p l (r i))

end Q484.Corners
