import Q484.Tensor.TileRatio
import Q484.Smooth.SliceDimension

namespace Q484.Tensor
open Q484.Smooth

set_option maxRecDepth 4096 in
theorem sliceRatio {H m N s d U : ℕ}
    (h : 2^s*m*2*U^300 ≤ 2^s*(N/2^s)) (hu : 2 ≤ U)
    (data : Fin d ≃ sliceData H m N s) :
    (H : ℝ) * (N : ℝ)^m ≤ (2 : ℝ)^(m*s) * d * (1+1/(U : ℝ)^300) := by
  have hd : d = H * (N / 2^s)^m := by
    simpa only [sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_congr data
  have hn : N ≤ 2^s * (N / 2^s) + 2^s - 1 := by
    have hm := Nat.mod_lt N (by positivity : 0 < 2^s)
    have he := Nat.mod_add_div N (2^s)
    omega
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) N)
    (Nat.cast_le.mpr hn) m
  refine (mul_le_mul_of_nonneg_left (hpow.trans (tileRatio h hu)) (Nat.cast_nonneg H)).trans_eq ?_
  rw [hd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow,
    mul_pow, ← pow_mul, Nat.mul_comm s m]
  ac_rfl

end Q484.Tensor
