import Q484.Tensor.CapacityH
import Q484.Tensor.CapacityLimits

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Smooth Real Filter
set_option maxHeartbeats 1000000

private theorem proper_count (L k : ℕ) (hl : 1 ≤ L) :
    ((1+L)^k - L^k) * L ≤ 2^k * L^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : (1+L)^k ≤ 2^k * L^k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have he : (1+L)^(k+1) - L^(k+1) = (1+L)^k + ((1+L)^k-L^k)*L := by
      rw [pow_succ, pow_succ, Nat.sub_mul, mul_add, mul_one]
      have hlt := Nat.mul_le_mul_right L (Nat.pow_le_pow_left (by omega : L ≤ 1+L) k)
      omega
    rw [he]
    exact (Nat.mul_le_mul_right L (Nat.add_le_add ha ih)).trans_eq
      (by rw [pow_succ, pow_succ]; ring)

/-- The auxiliary jet and passive register cost is at most a constant
per full selection. The bound uses the counts before any padding. -/
theorem passive_dimension {M D : ℕ → ℕ} (h : PaperScale M D)
    {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ᶠ i in atTop,
      let m := M i
      let L := ⌈X m ^ 3⌉₊
      let rest := (1+L)^k-L^k
      ∀ {H t : ℕ} {W : Type} [Fintype W],
      ((Fin k → Fin (m^k)) × (W × JetIndex t (jetOrder m)) ≃ Fin H) →
      t ≤ c*rest → Fintype.card W ≤ m^(c*rest) → 0 < H →
      log (H:ℝ) ≤ ((L^k:ℕ):ℝ) *
        (((k:ℝ)*k + 3*c*2^k) * log (smoothR m)) := by
  have hm : Tendsto (fun i => log (M i : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.m_top)
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (smooth_top.comp h.m_top)).eventually (eventually_ge_atTop 1),
    capacity_limits h one_pos] with i hm' hr hi
  intro m L rest H t W _ idx ht hw hH
  have hm0 : 1 ≤ log (m:ℝ) := hm'
  have hr0 : 1 ≤ log (smoothR m) := hr
  have hX : log (m:ℝ) ≤ X m := by
    unfold X logb
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
      (mul_le_of_le_one_right (zero_le_one.trans hm0)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have hL : log (m:ℝ) ≤ (L:ℝ) := hX.trans (le_trans
    (by simpa using pow_le_pow_right₀ (hm0.trans hX) (by decide : 1 ≤ 3) : X m ≤ X m ^ 3)
    (Nat.le_ceil _))
  have h1 : 1 ≤ L := hi.2.2.1
  have hfull : log (m:ℝ) ≤ ((L^k:ℕ):ℝ) := hL.trans
    (Nat.cast_le.mpr (by simpa using Nat.pow_le_pow_right h1 hk))
  have hrest : (rest:ℝ) * log (m:ℝ) ≤ 2^k * ((L^k:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg rest)).trans
      (by unfold rest; exact_mod_cast proper_count L k h1)
  have he := capacity_H (c := 1) idx ht hH (by simpa only [one_mul] using hw) hi.2.2.2.1
  push_cast at he hrest hfull
  rw [Nat.cast_pow]
  rw [← mul_assoc]
  refine he.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hr0))
  linarith only [mul_le_mul_of_nonneg_left hfull (show 0 ≤ (k:ℝ)*k by positivity),
    mul_le_mul_of_nonneg_left hrest (show 0 ≤ 3*(c:ℝ) by positivity)]

end Q484.TraceNext
