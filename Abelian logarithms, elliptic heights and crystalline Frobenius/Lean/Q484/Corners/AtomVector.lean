import Q484.Corners.Coordinate
import Q484.Compression.AtomPhase
import Q484.Compression.CollapsedEquiv

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {ι S τ : Type*} [Fintype ι]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]

theorem atom_vector (r : α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (w : ι → ℤ) (d : ι → (α → β) → (α → γ) → ℂ)
    (hd : ∀ f g, (∑ a, (w a : ℂ) * d a f g) = ∏ t, r (t, f t, g t)) :
    let P := ↥((fullSelectionIndices α (β × γ))ᶜ)
    let F := collapsedFull P (α → β)
    let j := (collapsedEquiv P (α → β)).symm
    ∀ (A : ↥F → S → ((τ → ℤ) →+ ℂ)) (z : ↥F → ((τ → ℤ) →+ ℂ))
      (δ : ι → ↥F → τ → ℤ) (proper : ι → (P ⊕ (α → β)) → ℂ)
      (c : ι → ℂ) (l : ↥F → S),
      (∀ a f, z (j f) (δ a (j f)) = ∑ g, d a f g * h g) →
      (∀ q : ↥((fullSelectionIndices α (β × γ))ᶜ),
        (∑ a, (w a : ℂ) * proper a (.inl q)) = ∏ i ∈ q.val.val, r i) →
      phaseLinear (((∑ a, (w a : ℂ) • atomPhase F A z (δ a) (proper a) (c a)) l).2) =
        phase (allSelections α (β × γ))
          (rowForm (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h))) r := by
  intro P F j A z δ proper c l hz hp
  rw [physical_phase_linear]
  apply congrArg phaseLinear
  funext x
  simp only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply,
    atomPhase, smul_eq_mul]
  cases x with
  | inl q =>
    have hn : Sum.inl q ∉ F := by
      intro hq
      obtain ⟨f, _, hf⟩ := Finset.mem_map.mp hq
      change Sum.inr f = Sum.inl q at hf
      cases hf
    simpa only [atomLinear, dif_neg hn, physicalVector] using hp q
  | inr f =>
    have ha (a : ι) : atomLinear F z (δ a) (proper a) (.inr f) =
        ∑ g, d a f g * h g := by
      have hf : Sum.inr f ∈ F := (j f).property
      rw [atomLinear, dif_pos hf]
      exact hz a f
    simp only [ha, physicalVector, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.sum_mul, hd]

end Q484.Corners
