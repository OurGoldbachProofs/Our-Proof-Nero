import Q484.Scales.Paper

namespace Q484.Stopping
open Q484.Scales Filter

theorem target_coeff_scale {m D : ℕ → ℕ} (h : PaperScale m D) (b : ℕ) (H : ℝ) :
    ∀ᶠ i in atTop, H ≤ (2:ℝ)^(m i) ∧
      ∀ n : ℕ, n ≤ b → (n.factorial : ℝ) * ((2:ℝ)^(m i))^n ≤ (2:ℝ)^((m i)^2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt H
  filter_upwards [h.m_top.eventually (eventually_ge_atTop N),
    h.m_top.eventually (eventually_ge_atTop b.factorial),
    h.m_top.eventually (eventually_ge_atTop (b+1))] with i hi hf hb
  have hpow : m i ≤ 2^(m i) := (Nat.lt_two_pow_self (n := m i)).le
  constructor
  · exact hN.le.trans (by exact_mod_cast hi.trans hpow)
  intro n hn
  have hfac : n.factorial ≤ 2^(m i) := (Nat.factorial_le hn).trans (hf.trans hpow)
  have hbound : n.factorial * (2^(m i))^n ≤ 2^((m i)^2) := by
    refine (Nat.mul_le_mul_right _ hfac).trans ?_
    rw [← pow_succ', ← pow_mul, sq (m i)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast hbound

end Q484.Stopping
