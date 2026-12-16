import Q484.Scales.CoordinateRows
import Q484.Scales.CoordinateWave
import Q484.Scales.ULimit

namespace Q484.Scales
open Filter Q484.Tensor Q484.Compression Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem PaperScale.coset_tile {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) {w : ℕ} (hw : 0 < w) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
      ∀ {b : ℕ} {σ : Type} (x : Fin w → Fin b → ℤ) (d : ℕ) (t : ℝ)
        (full : Finset σ), (∀ j, x j ≠ 0) → 0 ≤ t →
        (D i:ℝ)^(η + t*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d:ℝ) →
        full.Nonempty → full.card ≤ auxU k (m i) →
        let q := sideMultiplier (fun j => ‖x j‖) (D i) t η
        let V := auxU k (m i) * ((waveIndices (gridY (m i))).card + 1)
        let I₀ := ↥full → Fin (tileRows d (∏ j, q j))
        (∏ j, q j) * full.card * 2 * V^1000 ≤ d ∧
        2*(V:ℝ)^1000*(D i:ℝ)^((η/4)*(full.card:ℝ)) ≤ Fintype.card I₀ := by
  filter_upwards [h.absorb k ((2:ℝ)^w * 2) ((1001:ℕ):ℝ) ((2000:ℕ):ℝ)
    (show 0 < η/4 by positivity), h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 3)] with i hi hd hr
  intro b σ x d t full hx ht hb hfull hcard q V I₀
  have hD : (1:ℝ) ≤ D i := by exact_mod_cast hd
  have hp : (0:ℝ) < D i := zero_lt_one.trans_le hD
  have hF := Finset.card_pos.mpr hfull
  have hr' : 3 ≤ smoothR (m i) := hr
  have hv : (V:ℝ) ≤ (auxU k (m i):ℝ) * smoothR (m i)^2 := by
    dsimp [V]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [coordinate_grid_wave_card (m i) (by linarith)]
  simp only [Real.rpow_natCast] at hi
  have hsmall : (2:ℝ)^w * ((full.card:ℝ) * 2 * (V:ℝ)^1000) ≤ (D i:ℝ)^(η/4) := by
    have hc : (full.card:ℝ) ≤ auxU k (m i) := by exact_mod_cast hcard
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 1000) (by positivity) (by positivity))
      (by positivity : (0:ℝ) ≤ 2^w)) ?_
    rw [mul_pow, ← pow_mul, show 2*1000 = (2000:ℕ) by decide]
    rw [show (1001:ℕ) = 1000+1 by decide, pow_succ] at hi
    exact le_trans (le_of_eq (by simp only [mul_assoc, mul_comm, mul_left_comm])) hi
  let Q := ∏ j, q j
  have hq : 0 < Q := Finset.prod_pos fun j _ =>
    side_multiplier_pos (fun l => integral_side_norm_ge_one (x l) (hx l)) hD ht hη.le j
  have hQ : (Q:ℝ) ≤ (2:ℝ)^w * (d:ℝ) * (D i:ℝ)^(-η/2) :=
    integral_side_product_le x hw hx hD ht hη.le hb
  rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv] at hQ
  have hq' := (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hQ
  have hmain : (Q:ℝ) * ((full.card:ℝ)*2*(V:ℝ)^1000) * (D i:ℝ)^(η/4) ≤ d := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^w)
    refine le_trans (le_of_eq (by simp only [mul_assoc, mul_comm, mul_left_comm])) ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg Q))
      (Real.rpow_pos_of_pos hp (η/4)).le).trans ?_)
    rw [mul_assoc, ← Real.rpow_add hp, show η/4 + η/4 = η/2 by ring]
    exact hq'
  constructor
  · have hh := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤
        (Q:ℝ)*((full.card:ℝ)*2*(V:ℝ)^1000)) (Real.one_le_rpow hD (by positivity : 0 ≤ η/4))).trans hmain
    rw [← mul_assoc, ← mul_assoc] at hh
    exact_mod_cast hh
  · have hrow : 2*(V:ℝ)^1000*(D i:ℝ)^(η/4) ≤ (tileRows d Q:ℝ) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : (0:ℝ) < Q)
      have hc : (1:ℝ) ≤ full.card := by exact_mod_cast (show 1 ≤ full.card from hF)
      have hcover : (d:ℝ) ≤ (Q:ℝ) * (tileRows d Q:ℝ) := by
        rw [mul_comm]
        exact_mod_cast tileRows_cover d Q hq
      rw [← mul_assoc, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg Q) hc)
          (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (V:ℝ)^1000))
        (Real.rpow_pos_of_pos hp (η/4)).le).trans (by
          simpa only [mul_assoc] using hmain.trans hcover)
    have hpow : 2*(V:ℝ)^1000 ≤ (2*(V:ℝ)^1000)^full.card := by
      exact_mod_cast Nat.le_self_pow (show full.card ≠ 0 from hF.ne') (2*V^1000)
    have hh := pow_le_pow_left₀ (by positivity) hrow full.card
    rw [mul_pow] at hh
    dsimp [I₀]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow,
      Real.rpow_mul hp.le, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hh

end Q484.Scales


