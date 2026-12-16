import Q484.Scales.Absorption

namespace Q484.Compression
open Q484.Scales Filter

theorem coset_power_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) (a C z : ℝ) (hz : 1 ≤ z) :
    ∀ᶠ i in atTop, ∀ U : Fin k → ℕ,
      (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * smoothR (m i)^C) →
      ((∏ t, U t : ℕ) : ℝ) ≤ (2:ℝ)^(smoothR (m i)^z) ∧
      ((m i ^ k : ℕ) : ℝ) ≤ (2:ℝ)^(smoothR (m i)^z) := by
  have hu := (h.U_R 1 1 (show 0 < z by linarith)).const_mul_left (2 * (k:ℝ))
  filter_upwards [h.precision_square (a/2) C, h.m_top.eventually (eventually_ge_atTop 2),
    hu.def (show (0:ℝ) < 1 by norm_num)] with i hp hm hr
  have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hm₁ : (1:ℝ) ≤ m i := by linarith
  have hx : 1 ≤ X (m i) := by
    unfold X
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hm'
  have hx' : X (m i) ≤ (auxU 1 (m i):ℝ) := by
    exact (le_self_pow₀ hx (by decide : 10 * 1 ≠ 0)).trans (Nat.le_ceil _)
  have hs := smoothR_pos (m i)
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ 2 * (k:ℝ) * (auxU 1 (m i):ℝ)), abs_of_pos (Real.rpow_pos_of_pos hs z)] at hr
  have hpow : ((m i:ℝ)^2)^k ≤ (2:ℝ)^(smoothR (m i)^z) := by
    calc
      _ = ((2:ℝ)^(X (m i)))^(2*k) := by
        rw [X, Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by linarith : (0:ℝ) < m i), pow_mul]
      _ = (2:ℝ)^(X (m i) * ((2*k:ℕ):ℝ)) := by
        rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm]
        exact (mul_le_mul_of_nonneg_left hx' (by positivity)).trans hr
  unfold precision at hp
  rw [show 2 * (a / 2) = a by ring] at hp
  intro U hU
  rw [Nat.cast_prod, Nat.cast_pow]
  constructor
  · refine le_trans ?_ hpow
    calc
      _ ≤ ∏ _t : Fin k, (m i:ℝ)^2 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun t _ => (hU t).trans hp)
      _ = _ := by simp
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_self_pow₀ hm₁ (by decide : 2 ≠ 0)) k).trans hpow

end Q484.Compression


