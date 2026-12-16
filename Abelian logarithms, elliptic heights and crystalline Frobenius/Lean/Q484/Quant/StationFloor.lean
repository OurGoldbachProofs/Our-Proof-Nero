import Q484.Scales.Absorption
import Q484.Scales.UpperBudget

namespace Q484.Quant
open Filter Q484.Scales

theorem station_floor {m D : ℕ → ℕ} (h : PaperScale m D) {α a L C : ℝ}
    (hα : 0 < α) (ha : α < a) (hL : 0 < L) (hC : 0 < C) (c : ℝ) :
    ∀ᶠ i in atTop, ∃ n : ℕ,
      (n:ℝ) * L ≤ precision ((a+α)/2) (m i) (D i) / 3 ∧
      (m i:ℝ) * smoothR (m i)^c + 2 * (upperQ α (m i) (D i):ℝ) ≤ (n:ℝ) * C := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / C)
  have hn := (div_lt_iff₀ hC).mp hN
  have hp : 0 < α / 2 := by positivity
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0), h.absorb 1 1 0 c hp,
    h.absorb 1 12 0 0 hp, h.absorb 1 (3 * N * L) 0 0 (hα.trans ha)]
    with i hm hd hr h12 hl
  simp only [Real.rpow_zero, one_mul, mul_one] at hr h12 hl
  obtain ⟨hq, hq'⟩ := upperQ_bounds (a := α) hm hd h12
  refine ⟨N * upperQ α (m i) (D i), ?_, ?_⟩
  · have hd' : (0:ℝ) < D i := by exact_mod_cast hd
    have hb : (upperQ α (m i) (D i):ℝ) ≤ (m i:ℝ) * (D i:ℝ)^α := by
      linarith [Nat.cast_nonneg (α := ℝ) (upperQ α (m i) (D i))]
    rw [Nat.cast_mul, le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    unfold precision
    rw [show 2 * ((a+α)/2) = a+α by ring, Real.rpow_add hd']
    calc
      _ = 3 * (N:ℝ) * L * (upperQ α (m i) (D i):ℝ) := by ring
      _ ≤ (D i:ℝ)^a * ((m i:ℝ) * (D i:ℝ)^α) :=
        mul_le_mul hl hb (by positivity) (by positivity)
      _ = _ := by ring
  · rw [Nat.cast_mul]
    have hb := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (m i))).trans hq
    have hc := mul_le_mul_of_nonneg_right hn.le
      (Nat.cast_nonneg (α := ℝ) (upperQ α (m i) (D i)))
    linarith only [hb, hc]

end Q484.Quant
