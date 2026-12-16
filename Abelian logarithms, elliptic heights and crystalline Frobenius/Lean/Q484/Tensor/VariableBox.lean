import Q484.Quant.Budget
import Q484.Tensor.Gain

namespace Q484.Tensor
open Filter

-- Lines 1527–1531. The same η may be used at both tests.
theorem variable_box {w b : ℕ} (x : Fin w → Fin b → ℤ) (f : Fin w → ℝ)
    (n k : ℕ) {D N θ a η d frequency ε : ℝ}
    (hw : 0 < w) (hx : ∀ i, x i ≠ 0) (hD : 1 ≤ D) (hN : 0 < N)
    (hθ : 0 < θ) (ha : 0 < a) (hη : 0 < η) (hd : 0 < d)
    (hf : (1 + θ) * a * k * w ≤ frequency)
    (hlog : (frequency + η) * Real.log D + Real.log (∏ i, ‖x i‖) ≤ Real.log d)
    (he : ε ≤ η / (4 * w))
    (hshift : ∀ i, |f i| ≤ N * ‖x i‖ * D ^ ((1 + θ) * a * k + ε)) :
    let q := sideMultiplier (fun j => ‖x j‖) D ((1 + θ) * a * k) η
    let Q := ((∏ i, q i : ℕ) : ℝ)
    ((n : ℝ) * (η / 2 * Real.log D - w) ≤ Real.log ((⌈d / Q⌉₊ : ℝ)^n) ∧
      0 < Q ∧ Real.log (Q / d) ≤ -(η / 2 * Real.log D - w)) ∧
    (∑ i, |f i| / (N * q i)) + Q / d ≤
      (w : ℝ) * D ^ (-(η / (4 * w))) + (2 : ℝ)^w * D ^ (-η / 2) := by
  intro q Q
  have hD' := zero_lt_one.trans_le hD
  have ht : 0 ≤ (1 + θ) * a * k := by positivity
  have hp (i : Fin w) := zero_lt_one.trans_le (integral_side_norm_ge_one (x i) (hx i))
  have hb : D ^ (η + (1 + θ) * a * k * w) * (∏ i, ‖x i‖) ≤ d := by
    apply Q484.Quant.budget_of_log hD' (Finset.prod_pos fun i _ => hp i) hd
    linarith [mul_le_mul_of_nonneg_right hf (Real.log_nonneg hD)]
  refine ⟨gain_rectangle x n hw hx hD ht hη.le hd hb, ?_⟩
  refine cost_faces f (fun i => N * ‖x i‖) (fun i => N * (q i : ℝ))
    (D ^ ((1 + θ) * a * k + ε)) _ Q d _ ?_ hshift ?_ ?_
  · intro i
    exact mul_pos hN (Nat.cast_pos.mpr (side_multiplier_pos
      (fun j => integral_side_norm_ge_one (x j) (hx j)) hD ht hη.le i))
  · intro i
    have hsplit : η / (2 * (w : ℝ)) = 2 * (η / (4 * w)) := by
      have hw' : (w : ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring
    have hpow := Real.rpow_le_rpow_of_exponent_le hD
      (show (1 + θ) * a * k + ε ≤ -(η / (4 * w)) + ((1 + θ) * a * k + η / (2 * w))
        by linarith)
    rw [Real.rpow_add hD' (-(η / (4 * w))) _] at hpow
    have hq := side_scale_le (fun j => ‖x j‖) D ((1 + θ) * a * k) η i
    refine (mul_le_mul_of_nonneg_left hpow (mul_pos hN (hp i)).le).trans ?_
    calc
      _ = D ^ (-(η / (4 * w))) * (N * (‖x i‖ *
          D ^ ((1 + θ) * a * k + η / (2 * w)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hN.le)
        (Real.rpow_nonneg hD'.le _)
  · apply (div_le_iff₀ hd).2
    exact (integral_side_product_le x hw hx hD ht hη.le hb).trans (le_of_eq (by ring))

theorem variable_box_slack {ι : Type*} {l : Filter ι} {w : ℕ}
    {η : ℝ} (hw : 0 < w) (hη : 0 < η) (ε : ι → ℝ)
    (he : Tendsto ε l (nhds 0)) :
    ∀ᶠ i in l, ε i ≤ η / (4 * w) :=
  (he.eventually (gt_mem_nhds (show 0 < η / (4 * w) by positivity))).mono
    fun _ h => le_of_lt h

end Q484.Tensor
