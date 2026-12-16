import Q484.Scales.CriterionErrors
import Q484.Scales.CriterionBudget
import Q484.Scales.ULimit
import Q484.Scales.ExpLittle

namespace Q484.Scales
open Filter Asymptotics

theorem criterion_tail_budget {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (m i : ℝ)))
    {k : ℕ} (hk : 0 < k) (e g w : ℕ) :
    ∀ᶠ i in atTop, let U := auxU k (m i);
      ∀ loss M rows : ℝ, 0 ≤ rows → rows ≤ (2 : ℝ)^(U^e) → M ≤ (2 : ℝ)^(U^e) →
        loss ≤ 1 / (2 : ℝ)^(2^U - m i ^ g : ℕ) →
        loss + rows * (2 * M / (2 : ℝ)^(m i)) ≤ 1 / (2 : ℝ)^(U^w) := by
  have hU (z : ℕ) : ∀ᶠ i in atTop, 8 * auxU k (m i)^z ≤ m i := by
    have h := exp_little (F := fun i => (auxU k (m i) : ℝ)) (G := fun i => (m i : ℝ))
      ((hm.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi)
      (tendsto_natCast_atTop_atTop.comp hm)
      (((U_log k).comp_tendsto hm).trans hr) (z : ℝ) (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h.def (show (0 : ℝ) < 1/8 by norm_num)] with i hi
    simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (auxU k (m i) : ℝ)^z), Nat.abs_cast] at hi
    have hle : 8 * (auxU k (m i) : ℝ)^z ≤ (m i : ℝ) := by linarith
    exact_mod_cast hle
  filter_upwards [hU e, hU w, hm.eventually (eventually_ge_atTop 8),
    hm.eventually (grid_size hk (g+1+1))] with i he hw hi hg
  intro U loss M rows hrows hre hM hl
  have he' : 8 * U^e ≤ m i := he
  have hw' : 8 * U^w ≤ m i := hw
  have hmg : m i ^ g + m i ≤ 2 ^ U := by
    refine le_trans ?_ hg
    rw [pow_succ, pow_succ]
    have h₁ : 1 ≤ m i^g := one_le_pow₀ (by omega)
    have h₂ : m i^g ≤ m i^g * m i := by
      simpa using Nat.mul_le_mul_left (m i^g) (show 1 ≤ m i by omega)
    have h₃ : m i ≤ m i^g * m i := by simpa using Nat.mul_le_mul_right (m i) h₁
    have h₄ := Nat.mul_le_mul_left (m i^g * m i) (show 2 ≤ m i by omega)
    omega
  apply criterion_paired_tail hrows hre hM _ (by omega)
  exact hl.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (show U^w+1 ≤ 2^U - m i^g by omega)))

end Q484.Scales
