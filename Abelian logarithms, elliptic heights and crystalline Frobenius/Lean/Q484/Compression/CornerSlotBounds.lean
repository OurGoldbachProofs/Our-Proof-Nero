import Q484.Compression.CornerSlots
import Q484.Compression.LinearBounds
import Q484.Compression.MultiDegree

namespace Q484.Compression

variable {σ ι κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  {ρ : σ → ι → ℂ} {R : ℝ}

theorem cornerSlots_norm_le (hR : 1 ≤ R) (hρ : ∀ a i, ‖ρ a i‖ ≤ R)
    (q c : σ × Finset ι) :
    ‖cornerSlotsMatrix ρ q c‖ ≤ R ^ Fintype.card ι := by
  have hr : 0 ≤ R := le_trans zero_le_one hR
  simp only [cornerSlotsMatrix, Matrix.of_apply, cornerMatrix, cornerWeight]
  split
  · split
    · rw [norm_prod]
      calc
        _ ≤ ∏ _i ∈ c.2 \ q.2, R :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hρ q.1 i)
        _ = R ^ (c.2 \ q.2).card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ hR (Finset.card_le_univ _)
    · rw [norm_zero]; exact pow_nonneg hr _
  · rw [norm_zero]; exact pow_nonneg hr _

theorem cornerSlots_both_norm_le (hR : 1 ≤ R) (hρ : ∀ a i, ‖ρ a i‖ ≤ R)
    (q c : σ × Finset ι) :
    ‖cornerSlotsMatrix ρ q c‖ ≤ R ^ Fintype.card ι ∧
    ‖cornerSlotsMatrix (-ρ) q c‖ ≤ R ^ Fintype.card ι :=
  ⟨cornerSlots_norm_le hR hρ q c,
    cornerSlots_norm_le hR (ρ := -ρ) (fun a i => by simpa using hρ a i) q c⟩

theorem cornerSlots_substitution_bounds (hR : 1 ≤ R) (hρ : ∀ a i, ‖ρ a i‖ ≤ R)
    (e : κ → (σ × Finset ι) →₀ ℕ) (i j : κ) :
    ‖linearSubstitutionMatrix (cornerSlotsMatrix ρ) e i j‖ ≤
      (Fintype.card (σ × Finset ι) * R ^ Fintype.card ι) ^ (e j).degree ∧
    ‖linearSubstitutionMatrix (cornerSlotsMatrix (-ρ)) e i j‖ ≤
      (Fintype.card (σ × Finset ι) * R ^ Fintype.card ι) ^ (e j).degree := by
  have hr : 0 ≤ R ^ Fintype.card ι := pow_nonneg (le_trans zero_le_one hR) _
  exact ⟨substitution_coeff_norm_le (A := cornerSlotsMatrix ρ) hr
      (fun q c => (cornerSlots_both_norm_le hR hρ q c).1) (e j) (e i),
    substitution_coeff_norm_le (A := cornerSlotsMatrix (-ρ)) hr
      (fun q c => (cornerSlots_both_norm_le hR hρ q c).2) (e j) (e i)⟩

end Q484.Compression
