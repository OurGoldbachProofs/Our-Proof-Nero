import Q484.Tensor.SliceMatrix
import Q484.Smooth.SliceSize

namespace Q484.Tensor

variable {W Z I J F : Type} [Fintype I] [DecidableEq I] [Field F]
    (ops : Z → Matrix I I F) (words : W → List Z)
    (out : Matrix J I F) (input : Matrix I J F)
    (τ : F →+* ℂ)

theorem sliceMatrix_size {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ t i j, ‖τ (ops t i j)‖ ≤ b)
    (ho : ∀ i j, ‖τ (out i j)‖ ≤ a) (hi : ∀ i j, ‖τ (input i j)‖ ≤ a)
    (p : W × J) (j : J) :
    ‖τ (sliceMatrix ops words out input p j)‖ ≤
      (Fintype.card I : ℝ)^((words p.1).length+1) * a^2 * b^(words p.1).length := by
  rw [sliceMatrix_sliceK]
  exact Q484.Smooth.sliceK_size ops words out input τ ha hb hs ho hi (p.1, p.2, j)

theorem sliceMatrix_size_le [Nonempty I] {a b : ℝ} {n : ℕ}
    (hlen : ∀ w, (words w).length ≤ n) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hs : ∀ t i j, ‖τ (ops t i j)‖ ≤ b)
    (ho : ∀ i j, ‖τ (out i j)‖ ≤ a) (hi : ∀ i j, ‖τ (input i j)‖ ≤ a)
    (p : W × J) (j : J) :
    ‖τ (sliceMatrix ops words out input p j)‖ ≤
      (Fintype.card I : ℝ)^(n+1) * a^2 * b^n := by
  have hc : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hb0 := zero_le_one.trans hb
  refine (sliceMatrix_size ops words out input τ ha hb0 hs ho hi p j).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (Nat.succ_le_succ (hlen p.1))) (sq_nonneg a))
    (pow_le_pow_right₀ hb (hlen p.1)) (pow_nonneg hb0 _) (by positivity)

end Q484.Tensor
