import Q484.TraceNext.RealLoss
import Q484.Scales.CriterionBudget

namespace Q484.CompareFull
open Q484.Scales Q484.TraceFull Q484.TraceNext Filter Asymptotics
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private theorem grid_degree_lt {U m ℓ d₁ size : ℕ} {P R b c : ℝ}
    (hu : 1 ≤ U) (hp : 0 < P) (hr : 1 ≤ R) (hbc : b+1 ≤ c)
    (hs : (U:ℝ)^101 ≤ 1/4 * R)
    (hm : m*ℓ ≤ U) (hd : (d₁:ℝ) ≤ P*R^b) (hn : P*R^c ≤ (size:ℝ)) :
    U^100*((m*ℓ+2)*d₁) < size := by
  have hr0 := zero_lt_one.trans_le hr
  have ht : (U:ℝ)^100 * ((m:ℝ)*ℓ+2) < R := by
    have h₁ : (m:ℝ)*ℓ+2 ≤ 3*(U:ℝ) := by
      exact_mod_cast (show m*ℓ+2 ≤ 3*U by omega)
    calc
      _ ≤ (U:ℝ)^100 * (3*(U:ℝ)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 3*(U:ℝ)^101 := by rw [pow_succ (U:ℝ) 100, mul_left_comm]
      _ < R := by linarith only [hs,hr0]
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  rw [← mul_assoc]
  calc
    _ ≤ (U:ℝ)^100 * ((m:ℝ)*ℓ+2) * (P*R^b) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ < R * (P*R^b) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = P * R^(b+1) := by rw [Real.rpow_add hr0, Real.rpow_one]; ring
    _ ≤ P * R^c := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hbc) hp.le
    _ ≤ _ := hn

/-- At every node the interpolation degree is strictly smaller than the
side length. The chosen grid also has at most 2^U points in fixed dimension. -/
theorem gridAbsorb {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (b c : ℝ) (hbc : b+1 ≤ c) (v : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (M i)
      let R := smoothR (M i)
      let P := (M i:ℝ)*(D i)^(2*a)
      (∀ m ℓ d₁ size : ℕ, m*ℓ ≤ U → (d₁:ℝ) ≤ P*R^b → P*R^c ≤ (size:ℝ) →
        U^100*((m*ℓ+2)*d₁) < size) ∧
      (((⌈P*R^c⌉₊+1)^v:ℕ):ℝ) ≤ (2:ℝ)^(U:ℝ) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [hm.eventually (eventually_ge_atTop 2), hd.eventually (eventually_gt_atTop 0),
    hm.eventually (U_pos k), (smooth_top.comp hm).eventually (eventually_ge_atTop 1),
    (h.U_R k ((101:ℕ):ℝ) one_pos).bound (show (0:ℝ) < 1/4 by norm_num),
    realLossSquare hm hd hr hl ha c, hm.eventually (grid_size hk (3*v))]
      with i hm₂ hd₀ hu hr₁ hs hp hcount
  intro U R P
  have hpos : 0 < (M i:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs' : (U:ℝ)^101 ≤ 1/4 * R := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (auxU k (M i))) 101),
      abs_of_pos (smoothR_pos _)] using hs
  constructor
  · intro m ℓ d₁ size hw hd₁ hn
    exact grid_degree_lt hu (show 0 < P by unfold P; positivity) hr₁ hbc hs' hw hd₁ hn
  · have hceil : ⌈P*R^c⌉₊ ≤ (M i)^2 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_pow]; exact hp)
    have hsize : ⌈P*R^c⌉₊+1 ≤ (M i)^3 := grid_degree_succ hm₂ hceil
    have hnat : (⌈P*R^c⌉₊+1)^v ≤ 2^U :=
      (Nat.pow_le_pow_left hsize v).trans (by rw [← pow_mul]; exact hcount)
    rw [Real.rpow_natCast]
    exact_mod_cast hnat

end Q484.CompareFull
