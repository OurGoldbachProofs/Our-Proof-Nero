import Mathlib

namespace Q484.Tensor

/- Lines 710–738. The shift and side estimates have common scale N times
the norm of a basis vector. The loss from the last rectangle is separate. -/
theorem cost_faces {w : ℕ} (f scale side : Fin w → ℝ) (growth loss Q d tail : ℝ)
    (hs : ∀ i, 0 < side i)
    (hf : ∀ i, |f i| ≤ scale i * growth)
    (hq : ∀ i, scale i * growth ≤ loss * side i)
    (ht : Q / d ≤ tail) :
    (∑ i, |f i| / side i) + Q / d ≤ (w : ℝ) * loss + tail := by
  refine add_le_add ?_ ht
  calc
    _ ≤ ∑ _i : Fin w, loss := Finset.sum_le_sum fun i _ =>
      (div_le_iff₀ (hs i)).2 ((hf i).trans (hq i))
    _ = _ := by simp

theorem cost_padding {d Q : ℝ} (hd : 0 < d) (hQ : 0 < Q) (n : ℕ) :
    (((⌈d / Q⌉₊ : ℝ) * Q) / d) ^ n ≤ (1 + Q / d) ^ n := by
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have h := Nat.ceil_lt_add_one (show 0 ≤ d / Q by positivity)
  calc
    _ ≤ (d / Q + 1) * Q / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.le hQ.le) hd.le
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hQ.ne', one_mul, add_div, div_self hd.ne']

theorem cost_log_repeat {d Q D η : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (w n : ℕ) (hbudget : Q / d ≤ (2 : ℝ)^w * Real.exp (-(η / 2 * Real.log D))) :
    (n : ℝ) * (η / 2 * Real.log D - w) ≤ Real.log ((⌈d / Q⌉₊ : ℝ)^n) := by
  rw [Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have h := Real.log_le_log (show 0 < Q / d by positivity) hbudget
  rw [Real.log_div hQ.ne' hd.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp] at h
  refine le_trans ?_ (Real.log_le_log (show 0 < d / Q by positivity) (Nat.le_ceil _))
  rw [Real.log_div hd.ne' hQ.ne']
  have htwo := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)) (Nat.cast_nonneg (α := ℝ) w)
  linarith

/- The original state bound is applied before padding. -/
theorem cost_subtract {A I H d s δ : ℝ} (ha : 0 < A) (hi : 0 < I) (hh : 0 < H)
    (hstate : Real.log (A * I * H) ≤ s + Real.log d + δ) :
    Real.log I - (Real.log d + Real.log H + δ) ≤ s - Real.log A - 2 * Real.log H := by
  rw [Real.log_mul (mul_pos ha hi).ne' hh.ne', Real.log_mul ha.ne' hi.ne'] at hstate
  linarith

theorem cost_state {A I H d s original Q volume : ℝ} (n : ℕ)
    (ha : 0 < A) (hi : 0 < I) (hh : 0 < H) (ho : 0 < original)
    (hq : 0 < Q) (hv : 0 < volume)
    (hsize : Real.log original ≤ s + Real.log d)
    (hcount : A * I * H ≤ original * (((⌈volume / Q⌉₊ : ℝ) * Q) / volume)^n) :
    Real.log (A * I * H) ≤ s + Real.log d + n * (Q / volume) := by
  have h := Real.log_le_log (mul_pos (mul_pos ha hi) hh)
    (hcount.trans (mul_le_mul_of_nonneg_left (cost_padding hv hq n) ho.le))
  rw [Real.log_mul ho.ne' (by positivity), Real.log_pow] at h
  refine h.trans (add_le_add hsize (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
  exact (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Q / volume)).trans
    (by linarith)

open Filter

theorem cost_gain_limit {ι : Type*} {l : Filter ι} (A I H d s δ U : ι → ℝ)
    (hpos : ∀ᶠ i in l, 0 < A i ∧ 0 < I i ∧ 0 < H i ∧ 0 < Real.log (U i))
    (hstate : ∀ᶠ i in l, Real.log (A i * I i * H i) ≤ s i + Real.log (d i) + δ i)
    (hsmall : ∀ᶠ i in l, Real.log (d i) + Real.log (H i) + δ i ≤ Real.log (I i) / 2)
    (hlarge : Tendsto (fun i => Real.log (I i) / Real.log (U i)) l atTop) :
    Tendsto (fun i => (s i - Real.log (A i) - 2 * Real.log (H i)) / Real.log (U i))
      l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hpos, hstate, hsmall, tendsto_atTop.1 hlarge (2 * b)] with i hp hs hm hb
  rcases hp with ⟨ha, hi, hh, hu⟩
  have h := cost_subtract ha hi hh hs
  have h' := (le_div_iff₀ hu).1 hb
  apply (le_div_iff₀ hu).2
  linarith

end Q484.Tensor
