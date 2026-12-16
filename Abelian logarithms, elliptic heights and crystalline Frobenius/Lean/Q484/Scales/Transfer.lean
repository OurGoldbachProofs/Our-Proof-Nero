import Mathlib

open Filter Asymptotics

namespace Q484.Scales

theorem transfer_loglog {n m D : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm : ∀ᶠ i in atTop, n i ≤ m i ∧ m i ≤ 2 * n i)
    (h : (fun i => Real.log (Real.log (n i : ℝ)) ^ 2) =o[atTop]
      (fun i => Real.log (D i : ℝ))) :
    (fun i => Real.log (Real.log (m i : ℝ)) ^ 2) =o[atTop]
      (fun i => Real.log (D i : ℝ)) := by
  have ht : Tendsto (fun i => Real.log (n i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [hm, hn.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 2), h.def (show 0 < ε / 4 by positivity)]
    with i hi hn₂ hl hb
  have hn' : (2 : ℝ) ≤ n i := by exact_mod_cast hn₂
  have hnm : (n i : ℝ) ≤ m i := by exact_mod_cast hi.1
  have hmn : (m i : ℝ) ≤ 2 * (n i : ℝ) := by exact_mod_cast hi.2
  have hlo : 2 ≤ Real.log (m i : ℝ) :=
    hl.trans (Real.log_le_log (by linarith) hnm)
  have hup : Real.log (m i : ℝ) ≤ Real.log (n i : ℝ) ^ 2 := by
    have hsq : (m i : ℝ) ≤ (n i : ℝ) ^ 2 := by nlinarith
    have hu := Real.log_le_log (by linarith : (0 : ℝ) < m i) hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    nlinarith
  have hu := Real.log_le_log (by linarith : 0 < Real.log (m i : ℝ)) hup
  rw [Real.log_pow, Nat.cast_ofNat] at hu
  have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ Real.log (m i : ℝ))) hu 2
  simp only [Real.norm_eq_abs] at hb ⊢
  rw [abs_of_nonneg (sq_nonneg _)] at hb
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith

theorem transfer_log {n m D : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm : ∀ᶠ i in atTop, n i ≤ m i ∧ m i ≤ 2 * n i)
    (h : (fun i => Real.log (D i : ℝ)) =o[atTop]
      (fun i => Real.log (n i : ℝ))) :
    (fun i => Real.log (D i : ℝ)) =o[atTop]
      (fun i => Real.log (m i : ℝ)) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [hm, hn.eventually (eventually_ge_atTop 1), h.def hε] with i hi hn₁ hb
  have hn' : (1 : ℝ) ≤ n i := by exact_mod_cast hn₁
  have hnm : (n i : ℝ) ≤ m i := by exact_mod_cast hi.1
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'),
    abs_of_nonneg (Real.log_nonneg (hn'.trans hnm))]
  exact Real.log_le_log (by linarith) hnm

end Q484.Scales
