import Q484.Smooth.IdealNorm
import Q484.Smooth.SliceWord
import Q484.Tensor.SliceSelect
import Q484.Tensor.SliceBound

namespace Q484.OnePlaceFull
open Q484.Smooth Q484.Tensor
open scoped NumberField

theorem operatorHeight {F X J : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n : ℕ}
    (ops : Fin n × Bool → Matrix X X F) (out : Matrix J X F) (input : Matrix X J F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) (W : ℝ) (hW : 0 ≤ W)
    (hop : ∀ t i j, IdealClears G (ops t i j))
    (hout : ∀ i j, IdealClears G (out i j))
    (hin : ∀ i j, IdealClears G (input i j))
    (bound : ∀ (σ : F →ₐ[ℚ] ℂ) t i j, ‖σ (ops t i j)‖ ≤ W)
    (bOut : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ W)
    (bIn : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ W) :
    let D := G^(n+2)
    let cost := normalizedLogNorm D / Real.log 2 +
      Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n))
    D ≠ ⊥ ∧ normalizedLogNorm D / Real.log 2 ≤ cost ∧
      (∀ i j, IdealClears D (sliceMatrix ops word out input i j)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm D / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sliceMatrix ops word out input i j)‖) ≤ cost := by
  intro D cost
  refine ⟨pow_ne_zero _ hG, ?_, sliceMatrix_clear ops word out input G n
    (fun v => (word_length v).le) hop hout hin, ?_⟩
  · exact le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) (le_max_left _ _))
  · intro σ i j
    have hm : ‖σ (sliceMatrix ops word out input i j)‖ ≤
        (Fintype.card X : ℝ)^(n+1) * W^2 * W^n := by
      have h := sliceMatrix_size ops word out input σ.toRingHom
        hW hW (bound σ) (bOut σ) (bIn σ) i j
      rw [word_length] at h
      exact h
    unfold cost
    exact add_le_add le_rfl (Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl hm))

#print axioms operatorHeight
end Q484.OnePlaceFull
