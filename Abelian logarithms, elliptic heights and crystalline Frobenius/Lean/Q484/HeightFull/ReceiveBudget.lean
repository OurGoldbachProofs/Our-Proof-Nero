import Mathlib

namespace Q484.HeightGrid

/-- A placewise decay rate can be traded for one common truncation order.
The exponent includes the full tensor loss and the multiplier height. -/
theorem receive_local_budget (t cut : ℕ) (B ratio height bits decay : ℝ)
    (hB : 1 ≤ B) (hr : 0 ≤ ratio) (hh : 0 ≤ height)
    (hb : 0 ≤ bits) (hd : 0 < decay)
    (size : B ≤ (2 : ℝ)^bits) (small : ratio ≤ (2 : ℝ)^(-decay))
    (order : height + ((t : ℝ) + 1)*bits ≤ ((cut : ℝ) + 1)*decay) :
    let δ := (2 : ℝ)^(-(height + (t : ℝ)*bits))
    0 < δ ∧ δ ≤ B ∧ ratio < 1 ∧ B*ratio^(cut+1) ≤ δ ∧
      (2 : ℝ)^height * (δ * B^t) ≤ 1 := by
  intro δ
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < δ := Real.rpow_pos_of_pos h2 _
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1.le (neg_nonpos.mpr (by positivity))).trans hB
  · exact small.trans_lt (by simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt h1 (show -decay < 0 from neg_neg_of_pos hd))
  · refine (mul_le_mul size (pow_le_pow_left₀ hr small (cut+1))
      (pow_nonneg hr _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hB) size t) hpos.le) (by positivity)).trans ?_
    unfold δ
    rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, ← Real.rpow_add h2]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)

/-- Charge both exponential tails against the number of places times
the number of interpolation nodes, before rounding. -/
theorem receive_total_budget {V D : Type} [Fintype D] (s : Finset V)
    (α β tol a b slots bits : ℝ)
    (count : (s.card : ℝ) * Fintype.card D ≤ (2 : ℝ)^slots)
    (ha : a + slots + 1 ≤ -bits) (hb : b + slots + 1 ≤ -bits)
    (room : α + (2 : ℝ)^(-bits) + β ≤ tol) :
    α + (∑ _v ∈ s, ∑ _i : D, ((2 : ℝ)^a + (2 : ℝ)^b)) + β ≤ tol := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have each (z : ℝ) (hz : z + slots + 1 ≤ -bits) :
      (2 : ℝ)^slots * (2 : ℝ)^z ≤ (2 : ℝ)^(-bits) / 2 := by
    rw [← Real.rpow_add h2, le_div_iff₀ h2, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans (add_le_add (add_le_add le_rfl ?_) le_rfl) room
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
  rw [mul_add]
  linarith [each a ha,each b hb]

end Q484.HeightGrid
