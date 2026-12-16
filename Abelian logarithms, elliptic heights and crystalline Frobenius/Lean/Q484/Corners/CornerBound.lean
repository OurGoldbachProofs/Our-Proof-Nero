import Q484.Compression.DirectionalRank
import Q484.Compression.CollapseBounds
import Q484.Compression.RetainedBounds

noncomputable section
namespace Q484.Corners
open Q484.Compression
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {α β γ I : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]

theorem selection_corner_bound (r : α × β → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hr : ∀ x, ‖r x‖ ≤ R) (q c : ↥(allSelections α β)) :
    ‖cornerDownMatrix (allSelections α β) r q c‖ ≤ R ^ Fintype.card α := by
  have hv := (mem_allSelections _).mp c.property
  have inj : Function.Injective (fun x : ↥c.val => x.val.1) := by
    rintro ⟨⟨a,b⟩,hb⟩ ⟨⟨a',b'⟩,hb'⟩ he
    change a = a' at he
    subst a'
    exact Subtype.ext (Prod.ext rfl (hv a b b' hb hb'))
  have hc : c.val.card ≤ Fintype.card α := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj
  simp only [cornerDownMatrix, Matrix.of_apply, cornerWeight]
  split
  · rw [norm_prod]
    calc
      _ ≤ ∏ _i ∈ c.val \ q.val, R :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hr i)
      _ = R ^ (c.val \ q.val).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hR ((Finset.card_le_card Finset.sdiff_subset).trans hc)
  · rw [norm_zero]
    exact pow_nonneg (zero_le_one.trans hR) _

theorem corner_both_bound (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J : ℕ) {R H : ℝ} (hR : 1 ≤ R) (hr : ∀ i x, ‖ρ i x‖ ≤ R)
    (hh : ∀ g, ‖h g‖ ≤ H) :
    let full := fullSelectionIndices α (β × γ)
    let F := collapsedFull ↥(fullᶜ) (α → β)
    let K := max 1 (max (R ^ Fintype.card α)
      ((Fintype.card ↥full : ℝ) * R ^ Fintype.card α * H))
    let B := (max 1 ((Fintype.card (↥(fullᶜ) ⊕ (α → β)) : ℝ) * K)) ^
      (J + F.card * (m-1) - 1)
    ∀ i (a b : RetainedBox F m J),
      ‖retainedMatrix F m J (subEnd (directionalCorner (ρ i) h)) a b‖ ≤ B ∧
      ‖retainedMatrix F m J (subEnd (directionalCorner (-ρ i) h)) a b‖ ≤ B := by
  intro full F K B i a b
  have single (r : α × (β × γ) → ℂ) (ht : ∀ x, ‖r x‖ ≤ R) :
      ‖retainedMatrix F m J (subEnd (directionalCorner r h)) a b‖ ≤ B := by
    apply retainedMatrix_subEnd_bound F m J (R := K)
      (zero_le_one.trans (le_max_left _ _)) _ a b
    intro x y
    unfold directionalCorner collapsedSub
    apply cornerCollapse_norm_le (a := R ^ Fintype.card α)
      (b := R ^ Fintype.card α) (h := H) _ _ (fullDirectionMatrix_bound (β := β) h hh) x y
    · intro u v
      exact selection_corner_bound r hR ht u.val v.val
    · intro u v
      exact selection_corner_bound r hR ht u.val v.val
  exact ⟨single _ (hr i), single (-ρ i) (fun x => by simpa using hr i x)⟩

end Q484.Corners

