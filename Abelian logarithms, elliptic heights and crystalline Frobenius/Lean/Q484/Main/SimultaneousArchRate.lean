import Q484.Main.SimultaneousBudget

namespace Q484.Main
open Filter

theorem simultaneous_arch_rate {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      ⌊(N:ℝ)^δ⌋₊ * (n+1) ≤ ⌊(N:ℝ)^ε⌋₊ := by
  let δ := min (ε / 2) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have hr : 0 < ε - δ := sub_pos.mpr ((min_le_left _ _).trans_lt (by linarith))
  refine ⟨δ,hd,min_le_right _ _,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((n:ℝ)+1))] with N hN h
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (N:ℝ)^δ * (N:ℝ)^(ε-δ) :=
      mul_le_mul (Nat.floor_le (by positivity)) h (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp, show δ + (ε - δ) = ε by ring]

end Q484.Main
