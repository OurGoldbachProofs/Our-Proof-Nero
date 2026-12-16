import Q484.Smooth.SliceDimension

namespace Q484.Stopping
open Q484.Smooth

theorem physical_station_scale {H m₀ N s₀ U : ℕ} [Nonempty (sliceData H m₀ N s₀)]
    (hsize : H * N^m₀ ≤ 2^(U/2)) :
    Fintype.card (sliceData H m₀ N s₀) ≤ 2^U ∧ m₀*s₀ ≤ U ∧
    Real.log (Fintype.card (sliceData H m₀ N s₀)) / Real.log 2 ≤ (U : ℝ) := by
  have hp : 0 < Fintype.card (sliceData H m₀ N s₀) := Fintype.card_pos
  have h : 2^(m₀*s₀) * Fintype.card (sliceData H m₀ N s₀) ≤ 2^U := by
    refine le_trans ?_ (hsize.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2)))
    simp only [sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [Nat.mul_comm m₀ s₀, pow_mul, mul_left_comm, ← mul_pow]
    exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.mul_div_le N (2^s₀)) m₀)
  have hc := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(m₀*s₀))).trans h
  refine ⟨hc, (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_right _ hp).trans h), ?_⟩
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast hc)

end Q484.Stopping
