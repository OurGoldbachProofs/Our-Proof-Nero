import Q484.Criterion.ParameterLetter
import Q484.Criterion.WholeOpBound

namespace Q484.General
open Q484.Criterion MvPolynomial

variable {Ξ Ω ι F X W : Type} [Field F]

theorem parameter_letters_eq (Z : Ω → Matrix X X F) (S : Finset ι)
    (f : Ξ → ι → Ω) (weight : Ξ → ι → MvPolynomial W F) :
    (fun q => parameterLetter S (weight q) (fun j => Z (f q j))) =
      fun q => ∑ j ∈ S, weight q j • (Z (f q j)).map C := by
  funext q
  ext i y : 1
  simp [parameterLetter, Matrix.sum_apply, mul_comm]

theorem parameter_weight_grid {size d : ℕ} (τ : F →+* ℂ)
    (S : Finset ι) (weight : Ξ → ι → MvPolynomial W F) (node : W → Fin size)
    {L : ℝ} (hd : ∀ q j, j ∈ S → (weight q j).totalDegree ≤ d)
    (hm : ∀ q, (∑ j ∈ S, ∑ e ∈ (weight q j).support, ‖τ ((weight q j).coeff e)‖) ≤ L)
    (q : Ξ) :
    (∑ j ∈ S, ‖τ (eval (fun i => ((node i).val : F)) (weight q j))‖) ≤
      L * (max 1 (size : ℝ))^d := by
  have hx (i : W) : ‖τ ((node i).val : F)‖ ≤ max 1 (size : ℝ) := by
    rw [map_natCast, Complex.norm_natCast]
    exact (Nat.cast_le.mpr (node i).isLt.le).trans (le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm q) (by positivity :
    (0 : ℝ) ≤ (max 1 (size : ℝ))^d))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => wholeEvalBound τ (fun i => ((node i).val : F))
    (weight q j) (le_max_left _ _) hx (hd q j hj) le_rfl

end Q484.General
