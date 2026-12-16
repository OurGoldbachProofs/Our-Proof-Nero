import Q484.Tensor.SliceReal
import Q484.Upper.GridIndex
import Q484.Spectral.OperatorPower
import Q484.Smooth.Relative

namespace Q484.Tensor
open Q484.Upper Q484.Smooth Q484.Spectral
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {H m N s d : ℕ}

-- Upper uses input first. The supplied tensor is the sliceK array in
-- joint_grid_from_shifts_full, before its indices are permuted.
theorem upperBaseBounds [Nonempty (sliceData H m N s)]
    (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s) (e : Fin d ≃ sliceData H m N s)
    (tensor : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s → K)
    (τ : K →ₐ[ℚ] ℂ) (G : Ideal (𝓞 K)) {B δ : ℝ}
    (hB : 0 ≤ B) (hd : δ < 1)
    (hden : ∀ a, IdealClears G (tensor a))
    (hb : ∀ (σ : K →+* ℂ) a, ‖σ (tensor a)‖ ≤ B)
    (he : Real.sqrt (∑ a, ‖τ (tensor a) - exactTest N s m H a‖^2) ≤
      δ * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2)) :
    let base := tensor ∘ gridIndex w e
    let V := arrayNorm (identityEntry (m*s) d)
    (∀ j, IdealClears G (base j)) ∧
    (∃ j, base j ≠ 0) ∧
    (∀ σ : K →ₐ[ℚ] ℂ, arrayNorm (fun j => σ (base j)) + 1 ≤
      Real.sqrt (Fintype.card (Entry (m*s) d)) * B + 1) ∧
    arrayNorm (fun j => τ (base j)) ≤ δ * V + V ∧
    V ≤ Real.sqrt (Fintype.card (Entry (m*s) d)) ∧
    arrayNorm ((fun j => τ (base j)) - identityEntry (m*s) d) ≤ δ * V := by
  intro base V
  have herr : arrayNorm ((fun j => τ (base j)) - identityEntry (m*s) d) ≤ δ * V :=
    gridIndex_error w e (fun a => τ (tensor a)) δ he
  refine ⟨fun j => hden _, ?_, ?_, ?_, ?_, herr⟩
  · by_contra! h
    have ht (a) : tensor a = 0 := by
      obtain ⟨j,rfl⟩ := (gridIndex w e).surjective a
      exact h j
    have hp : 0 < Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) :=
      lt_of_lt_of_le zero_lt_one (exactTest_norm_ge_one N s m H)
    simp only [ht, map_zero, zero_sub, norm_neg] at he
    exact (not_lt_of_ge he) (mul_lt_of_lt_one_left hp hd)
  · intro σ
    apply add_le_add_left
    simpa using arrayNorm_of_uniform_error (fun j => σ (base j)) 0 B hB
      (fun j => by simpa [base] using hb σ.toRingHom (gridIndex w e j))
  · have h := arrayNorm_add_le ((fun j => τ (base j)) - identityEntry (m*s) d)
      (identityEntry (m*s) d)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_left herr _)
  · have h := arrayNorm_of_uniform_error (identityEntry (m*s) d) 0 1 zero_le_one
      (fun j => by simp only [Pi.zero_apply, sub_zero, identityEntry]; split <;> simp)
    simpa [V] using h

end Q484.Tensor
