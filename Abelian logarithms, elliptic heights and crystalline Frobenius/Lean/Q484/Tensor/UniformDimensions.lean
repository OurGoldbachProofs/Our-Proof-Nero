import Q484.Tensor.UniformFiberCost
import Q484.Tensor.UniformGain
import Q484.Tensor.InputVolume
import Q484.Tensor.SliceRatio

namespace Q484.Tensor
open Real Q484.Smooth
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem uniform_data_le {X Y H m N s d U : ℕ}
    (data : Fin d ≃ sliceData H m N s)
    (hx : X = N^m * Y) (hH : Y = H) (hX : X ≤ 2^(U/2)) : d ≤ 2^U := by
  calc
    d = H * (N / 2^s)^m := by
      simpa only [sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_congr data
    _ ≤ H * N^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
    _ = X := by rw [hx, hH, Nat.mul_comm]
    _ ≤ 2^(U/2) := hX
    _ ≤ 2^U := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)

theorem uniform_dimensions {X Y H m N s d U V r : ℕ} [NeZero N]
    (data : Fin d ≃ sliceData H m N s) (hd : 0 < d)
    (hu : 2 ≤ U) (hv : U ≤ V) (hr : 0 < r) (hy : 0 < Y)
    (hx : X = N^m * Y) (hH : Y = H) (hX : X ≤ 2^(U/2))
    (hs : r*V^1000 ≤ N^m)
    (hf : 2^s*m*2*U^300 ≤ 2^s*(N/2^s))
    (haux : log d + log Y + 1 + 7*log 2 + 600*log U ≤ log r) :
    let a := uniformActive (N^m) r V
    0 < a ∧ a*r ≤ 2^U ∧ a*r*Y ≤ 2^U ∧ Y ≤ 2^(U^2) ∧
    (a:ℝ)*r*Y ≤ 2^(m*s)*d*(1+1/(U:ℝ)^200) ∧
    7*log 2 + 600*log U ≤ ((m*s:ℕ):ℝ)*log 2 - log a - 2*log Y := by
  intro a
  have hN : 0 < N := NeZero.pos N
  have hU : 0 < U := by omega
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  obtain ⟨hlo,hhi⟩ := uniform_shape hr (hu.trans hv) hs
  have ha : 0 < a := by
    have hz : 0 < a*r := (pow_pos hN m).trans_le hlo
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at hz
    omega
  have hε : 1/(V:ℝ)^700 ≤ 1/(U:ℝ)^300 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_right₀ hu' (by decide : 300 ≤ 700)).trans
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hv) _)
  have htile : ((a*r*Y:ℕ):ℝ) ≤ (1+1/(U:ℝ)^300)*X := by
    rw [hx,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,← mul_assoc (1+_),mul_comm (1+_)]
    exact mul_le_mul_of_nonneg_right
      (hhi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) (by positivity))) (by positivity)
  have hlabel : (X:ℝ) ≤ H*(N:ℝ)^m*(1+1/(U:ℝ)^300) := by
    rw [hx,hH,Nat.cast_mul,Nat.cast_pow,mul_comm ((N:ℝ)^m)]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  obtain ⟨hc,hsize,vol⟩ := packed_input_volume hu hX hy htile hlabel (sliceRatio hf hu data)
  have hy' : Y ≤ 2^(U^2) :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hr)).trans (hsize.trans
      (Nat.pow_le_pow_right (by decide) (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))))
  exact ⟨ha,hc,hsize,hy',vol,uniform_gain a r Y (m*s) U d (by omega) hd ha hr hy vol haux⟩

end Q484.Tensor
