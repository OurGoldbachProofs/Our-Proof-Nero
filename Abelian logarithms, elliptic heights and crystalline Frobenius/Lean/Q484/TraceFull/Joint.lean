import Q484.AddChange.IdealEnvelope
import Q484.AddChange.LetterSum
import Q484.Local.PlaceProduct
import Q484.Criterion.CorrectedFrob

namespace Q484.TraceFull
open NumberField Q484.Local Q484.Smooth Q484.AddChange Q484.Criterion

/-- Section 3.5. The archimedean part of the joint size is a maximum
over embeddings, whereas the ideal contribution is normalized by degree. -/
theorem joint_sample {F U V : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
    (M : Matrix U V F) (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ i j, IdealClears G (M i j)) (H : ℝ)
    (h : ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (M i j)‖) ≤ H)
    (hH : normalizedLogNorm G / Real.log 2 ≤ H)
    (X : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (U × V))
    (hx : ∀ σ i j, X σ (i,j) = σ (M i j)) :
    jointEnvelope (fun z => ∃ i j, M i j = z) (H * Real.log 2) ∧
    ∀ σ, ‖X σ‖ ≤ Real.sqrt (Fintype.card (U × V)) * (2 : ℝ)^H := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have arch (σ : F →ₐ[ℚ] ℂ) (i : U) (j : V) :
      ‖σ (M i j)‖ ≤ Real.exp (H * Real.log 2 - normalizedLogNorm G) := by
    have hs := h σ i j
    rw [Real.logb, ← add_div, div_le_iff₀ hl] at hs
    refine (le_max_right (1 : ℝ) _).trans ?_
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact le_sub_iff_add_le'.mpr hs
  constructor
  · have he := ideal_joint_envelope G hG (fun z => ∃ i j, M i j = z)
      (by rintro _ ⟨i,j,rfl⟩; exact clear i j)
      (fun _ => H * Real.log 2 - normalizedLogNorm G)
      (fun _ => sub_nonneg.mpr ((div_le_iff₀ hl).mp hH))
      (by rintro v _ ⟨i,j,rfl⟩; exact arch v.embedding.toRatAlgHom i j)
    refine he.mono (fun _ hz => hz) ?_
    rw [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul]
    exact le_of_eq (by ring)
  · have hn : 0 ≤ normalizedLogNorm G := by
      have hpos : 0 < Ideal.absNorm G :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hG)
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hpos))
        (Nat.cast_nonneg _)
    intro σ
    rw [← sub_zero (X σ)]
    apply corrected_frob_bound _ _ (by positivity)
    rintro ⟨i,j⟩
    simp only [hx, PiLp.zero_apply, sub_zero]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    exact (arch σ i j).trans (Real.exp_le_exp.mpr (sub_le_self _ hn))

end Q484.TraceFull
