import Q484.Scales.Absorption
import Q484.Tensor.Sides
import Q484.Compression.Tile

namespace Q484.Scales
open Filter Q484.Tensor Q484.Compression
set_option maxHeartbeats 900000

theorem PaperScale.coordinate_rows {m D : ℕ → ℕ} (h : PaperScale m D)
    {w : ℕ} (hw : 0 < w) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
      ∀ {b : ℕ} (x : Fin w → Fin b → ℤ) (d : ℕ) (t : ℝ), (∀ j, x j ≠ 0) → 0 ≤ t →
        (D i:ℝ)^(η + t*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d:ℝ) →
        let q := sideMultiplier (fun j => ‖x j‖) (D i) t η
        smoothR (m i)^8 ≤ (tileRows d (∏ j, q j):ℝ) := by
  filter_upwards [h.absorb 1 ((2:ℝ)^w) 0 ((8:ℕ):ℝ) (show 0 < η/2 by positivity),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hi hd
  intro b x d t hx ht hb q
  have hD : (1:ℝ) ≤ D i := by exact_mod_cast hd
  have hp : (0:ℝ) < D i := zero_lt_one.trans_le hD
  simp only [Real.rpow_zero, mul_one, Real.rpow_natCast] at hi
  let Q := ∏ j, q j
  have hq : 0 < Q := Finset.prod_pos fun j _ =>
    side_multiplier_pos (fun l => integral_side_norm_ge_one (x l) (hx l)) hD ht hη.le j
  have hQ : (Q:ℝ) ≤ (2:ℝ)^w * (d:ℝ) * (D i:ℝ)^(-η/2) :=
    integral_side_product_le x hw hx hD ht hη.le hb
  rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv] at hQ
  have hq' := (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hQ
  have hmul := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg Q)).trans hq'
  have hbound : smoothR (m i)^8*(Q:ℝ) ≤ d := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^w)
    linarith only [hmul]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hq : (0:ℝ) < Q)
  exact hbound.trans (by exact_mod_cast tileRows_cover d Q hq)

end Q484.Scales
