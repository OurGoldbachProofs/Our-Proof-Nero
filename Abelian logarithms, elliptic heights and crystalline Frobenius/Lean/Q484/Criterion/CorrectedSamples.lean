import Q484.Criterion.OneEquation
import Q484.Tensor.Path

namespace Q484.Criterion

open Q484.Tensor

/- The archimedean product estimate at lines 4773–4782. One error is
charged per factor. The spare factor B allows t = 0 without subtraction. -/
theorem corrected_product_error {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (t : ℕ) (x y : Fin t → ℂ) (hx : ∀ r, ‖x r‖ ≤ B)
    (hy : ∀ r, ‖y r‖ ≤ B) (he : ∀ r, ‖x r - y r‖ ≤ δ) :
    ‖(∏ r, x r) - ∏ r, y r‖ ≤ t * δ * B ^ t := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  induction t with
  | zero => simp
  | succ t ih =>
    let X := ∏ r : Fin t, x r.succ
    let Y := ∏ r : Fin t, y r.succ
    have hX : ‖X‖ ≤ B ^ t := by
      unfold X
      rw [norm_prod]
      calc
        _ ≤ ∏ _r : Fin t, B := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
          intro r _
          exact hx r.succ
        _ = _ := by simp
    have hXY : ‖X - Y‖ ≤ t * δ * B ^ t :=
      ih (fun r => x r.succ) (fun r => y r.succ)
        (fun r => hx _) (fun r => hy _) (fun r => he _)
    rw [Fin.prod_univ_succ x, Fin.prod_univ_succ y]
    change ‖x 0 * X - y 0 * Y‖ ≤ _
    rw [show x 0 * X - y 0 * Y = (x 0 - y 0) * X + y 0 * (X - Y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ δ * B ^ t + B * (t * δ * B ^ t) :=
        add_le_add (mul_le_mul (he 0) hX (norm_nonneg _) hd)
          (mul_le_mul (hy 0) hXY (norm_nonneg _) hb)
      _ ≤ δ * B ^ t * B + B * (t * δ * B ^ t) :=
        add_le_add (le_mul_of_one_le_right (by positivity) hB) le_rfl
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

variable {I R C E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Apply the one-equation kernel approximation simultaneously at every
sample. Each matrix entry is a coordinate functional of norm at most one.
The same approximants work for every power, index and weight system. -/
theorem corrected_samples [Fintype I]
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (d f : I → ℂ) (Z : I → E) (a : I)
    (coord : R → C → E →L[ℂ] ℂ) (hc : ∀ i j, ‖coord i j‖ ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (close : ∀ i, ∃ z ∈ W ⊓ LinearMap.ker Φ.toLinearMap,
      ‖transformedSample d f Z a i - z‖ ≤ δ) :
    ∃ Y : I → E, (∀ i, Y i ∈ W ⊓ LinearMap.ker Φ.toLinearMap) ∧
      (∀ i, ‖transformedSample d f Z a i - Y i‖ ≤ δ) ∧
      ∀ (t : ℕ) (r : Fin t → R) (s : Fin t → C) (w : I → ℂ),
        ‖(∑ i, w i * pathTensor (Matrix.of fun u v =>
          coord u v (transformedSample d f Z a i)) r s) -
          ∑ i, w i * pathTensor (Matrix.of fun u v => coord u v (Y i)) r s‖ ≤
        ∑ i, ‖w i‖ * (t * δ * (‖transformedSample d f Z a i‖ + 1) ^ t) := by
  classical
  choose Y hY he using close
  refine ⟨Y, hY, he, ?_⟩
  intro t r s w
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hcoord (u : R) (v : C) (x : E) : ‖coord u v x‖ ≤ ‖x‖ :=
    ((coord u v).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hc u v))
  simp only [pathTensor, Matrix.of_apply]
  apply corrected_product_error (by simp) hd
  · intro k
    exact (hcoord _ _ _).trans (le_add_of_nonneg_right zero_le_one)
  · intro k
    refine (hcoord _ _ _).trans ?_
    have h := norm_sub_le (transformedSample d f Z a i)
      (transformedSample d f Z a i - Y i)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl ((he i).trans hd1))
  · intro k
    rw [← map_sub]
    exact (hcoord _ _ _).trans (he i)

end Q484.Criterion
