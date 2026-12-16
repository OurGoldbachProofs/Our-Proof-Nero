import Q484.Scales.CoordinateGrid
namespace Q484.Stopping
open Filter Q484.Scales

theorem node_floor {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, let U := auxU k (m i)
      let s := gridS k (m i)
      ∀ n : ℕ, n ≤ U → 2^s*n*2*U^300 ≤ 2^s*((m i)^k/2^s) := by
  filter_upwards [h.grid_dyadic hk, h.coordinate_charge_scale k,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hd hu hp hr
  intro U s n hn
  have hU : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U from hp)
  have hle : (n:ℝ)*2*(U:ℝ)^300 ≤ smoothR (m i)^20 := by
    apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ smoothR (m i) from hr) (by decide : 1 ≤ 20))
    rw [pow_one]
    calc
      _ ≤ (U:ℝ)*2*(U:ℝ)^300 := by gcongr
      _ = 2*(U:ℝ)^301 := by rw [pow_succ]; ring
      _ ≤ 16*(U:ℝ)^501 := by gcongr <;> norm_num
      _ ≤ _ := hu
  have hn' : n*2*U^300 ≤ (m i)^k/2^s := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^s)).mpr
    rw [mul_comm]
    exact_mod_cast (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ 2^s)).trans hd.2
  simpa only [mul_assoc] using Nat.mul_le_mul_left (2^s) hn'
end Q484.Stopping
