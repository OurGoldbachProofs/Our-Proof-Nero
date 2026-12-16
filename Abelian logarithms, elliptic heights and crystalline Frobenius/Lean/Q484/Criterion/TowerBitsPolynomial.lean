import Q484.Scales.Paper
namespace Q484.Criterion
open Q484.Scales Filter Asymptotics

theorem towerBitsPolynomial {m b t : ℕ → ℕ} (h : PaperScale m t)
    (hb : (fun r => Real.log ((2:ℝ)^b r)) =o[atTop] (fun r => Real.log (t r:ℝ)))
    (c e : ℕ) :
    ∀ᶠ r in atTop, (2:ℝ)^(c*(b r + 1)) * ((m r : ℝ)^e + 1) ≤ (m r:ℝ)^(2*c+(e+1)) := by
  have H := exp_little (F := fun r => (2:ℝ)^b r) (G := fun r => (m r:ℝ))
    (Eventually.of_forall fun _ => by positivity) (tendsto_natCast_atTop_atTop.comp h.m_top)
    (hb.trans h.log_D) 1 (show (0:ℝ) < 1 by norm_num)
  filter_upwards [H.def (show (0:ℝ) < 1 by norm_num),
    h.m_top.eventually (eventually_ge_atTop 2)] with r hr hm
  have hm' : (2:ℝ) ≤ m r := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ m r := by linarith
  simp only [one_mul, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (m r : ℝ) by positivity),
    abs_of_pos (show 0 < (2:ℝ)^b r by positivity)] at hr
  rw [Nat.mul_comm c, pow_mul, pow_succ (2:ℝ), pow_add (m r:ℝ), pow_mul, sq, pow_succ (m r:ℝ) e]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hr hm' (by norm_num) (by positivity)) c) ?_ (by positivity) (by positivity)
  nlinarith [show 1 ≤ (m r:ℝ)^e from one_le_pow₀ h1, mul_le_mul_of_nonneg_left hm'
    (show 0 ≤ (m r:ℝ)^e by positivity)]

end Q484.Criterion


