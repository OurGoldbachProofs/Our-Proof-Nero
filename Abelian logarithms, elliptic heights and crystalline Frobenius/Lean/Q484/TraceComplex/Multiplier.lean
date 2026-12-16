import Q484.TraceFull.Original

namespace Q484.TraceComplex
open NumberField Module Q484.Readout Q484.Criterion Q484.Local Q484.Smooth
open Q484.TraceFull Q484.Division
open scoped NumberField nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem complexRadius (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (P w : ℝ) (q : ℕ) (hp : 0 ≤ P)
    (hw : w * (finrank ℚ F : ℝ) ≤ ((Finset.univ.filter good).card : ℝ)) :
    w * (P / 3) - q ≤ ∑ σ : F →ₐ[ℚ] ℂ, 1 / (finrank ℚ F : ℝ) *
      (if good σ then P / 3 else -(q : ℝ)) := by
  have hd : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  have hw' : w ≤ ∑ _σ ∈ Finset.univ.filter good, (1 : ℝ) / finrank ℚ F := by
    rw [← Finset.sum_div, le_div_iff₀ hd]
    simpa using hw
  have hq : (∑ _σ : F →ₐ[ℚ] ℂ, 1 / (finrank ℚ F : ℝ) * q) = (q : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    field_simp
  refine (sub_le_sub (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ P / 3)) (le_refl (q : ℝ))).trans ?_
  rw [Finset.sum_mul, Finset.sum_filter]
  nth_rw 1 [← hq]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro σ _
  by_cases h : good σ
  · rw [if_pos h, if_pos h]
    exact sub_le_self _ (by positivity)
  · rw [if_neg h, if_neg h, zero_sub, mul_neg]

set_option maxHeartbeats 1200000 in
/-- Lines 4712–4737. The two radii apply to conjugation-stable sets.
Both distinguished embeddings lie outside the selected set. -/
theorem complexMultiplier (fw : complexBallApproximation F) (q t : ℕ)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) (σ₀ : F →ₐ[ℚ] ℂ)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hconj : ∀ σ, good σ → good (conjEmbedding σ)) (hbad : ¬good σ₀)
    (P H w : ℝ) (hp : 0 ≤ P) (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (hw : w * (finrank ℚ F : ℝ) ≤ ((Finset.univ.filter good).card : ℝ))
    (budget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      2 * q + t * H ≤ w * (P / 3)) :
    ∃ ξ : F, ξ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 : F)^q) *
      ((G ^ t : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, good σ → ‖σ ξ‖ ≤ (2 : ℝ)^(P/3)) ∧
      (∀ σ : F →ₐ[ℚ] ℂ, ¬good σ →
        ‖σ ξ - originalCenter σ₀ σ‖ ≤ (2 : ℝ)^(-(q : ℤ))) := by
  let I := enlargedIdeal (F := F) q ∅ (fun _ => 0)
  have hi : I ≠ 0 := enlargedIdeal_ne_zero q ∅ _ (by simp)
  have hc : discCost I = Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) + q := by
    unfold I
    rw [enlargedIdeal_discCost q ∅ _ (by simp)]
    simp
  have hcost := original_cost I hi G hG t (le_refl (normalizedLogNorm G))
  rw [hc] at hcost
  have hcost' := hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH
    (Nat.cast_nonneg t)))
  have hstable (σ : F →ₐ[ℚ] ℂ) : good (conjEmbedding σ) ↔ good σ :=
    ⟨fun h => by simpa using hconj _ h, hconj σ⟩
  obtain ⟨ξ,hξ,hcenter⟩ := centeredDiscCover_of_fw fw _
    (mul_ne_zero hi (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero t hG)))
    0 (halfCenter σ₀) (fun σ => if good σ then P / 3 else -(q : ℝ))
    (halfCenter_conj σ₀) (fun σ => by simp only [hstable σ])
    (le_trans (by linarith only [hcost',budget]) (complexRadius good P w q hp hw))
  refine ⟨ξ, ?_, ?_, ?_⟩
  · simpa [I, enlargedIdeal] using hξ
  · intro σ hσ
    have h₀ : σ ≠ σ₀ := fun e => hbad (e ▸ hσ)
    have h₁ : σ ≠ conjEmbedding σ₀ := fun e => hbad ((hstable σ₀).mp (e ▸ hσ))
    simpa [halfCenter, h₀, h₁, hσ] using hcenter σ
  · intro σ hσ
    change ‖σ ξ - halfCenter σ₀ σ‖ ≤ _
    simpa only [if_neg hσ, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, zpow_neg, zpow_natCast] using hcenter σ

end Q484.TraceComplex

