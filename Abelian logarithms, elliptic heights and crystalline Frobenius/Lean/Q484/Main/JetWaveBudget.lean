import Q484.Main.JetMaskBudget
import Q484.Criterion.DiscYScale

namespace Q484.Main
open Q484.Scales Q484.Criterion Q484.Smooth Filter
set_option exponentiation.threshold 1100

private theorem jet_wave_charge {R : ℝ} {W n U : ℕ} (hr : 1 ≤ R)
    (hw : (W:ℝ) ≤ 2*R) (hn : n ≤ U) (hu : 16*(U:ℝ)^501 ≤ R) :
    ((W*n*(8*U^500):ℕ):ℝ) ≤ R^3 := by
  push_cast
  have hn' : (n:ℝ) ≤ U := by exact_mod_cast hn
  have h0 : 0 ≤ R := zero_le_one.trans hr
  calc
    _ ≤ 2*R*U*(8*(U:ℝ)^500) := by gcongr
    _ = R*(16*(U:ℝ)^501) := by rw [pow_succ (U:ℝ) 500]; ring
    _ ≤ R*R := mul_le_mul_of_nonneg_left hu h0
    _ ≤ R^3 := by rw [← sq]; exact pow_le_pow_right₀ hr (by decide)

theorem jet_wave_budget {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) (b c : ℕ) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let R := smoothR (m i)
    let W := (waveIndices (gridY (m i))).card
    let n := k*(3*2^k)
    let Y := Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊)
    ((W*n*(8*U^500):ℕ):ℝ) ≤ R^3 ∧
    W*(n*(Y*(b+4*c)))*(4*U^500) ≤ ⌊R^20⌋₊ := by
  have hk' : 0 < k := by omega
  filter_upwards [scale.coordinate_grid hk' (b := 1) zero_lt_one,
    scale.coordinate_charge_scale k, discYScale scale k,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 1 ((b+4*c:ℕ):ℝ)))]
    with i grid charge reg large
  intro U R W n Y
  have hr : 1 ≤ R := (le_max_left _ _).trans large
  have hc : ((b+4*c:ℕ):ℝ) ≤ R := (le_max_right _ _).trans large
  have hy : (Y:ℝ) ≤ R := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans reg
  have small := jet_wave_charge hr (coordinate_grid_wave_card _ hr) grid.2.2.2.2.1 charge
  refine ⟨small, Nat.le_floor ?_⟩
  have h : W*(n*(Y*(b+4*c)))*(4*U^500) ≤ W*n*(8*U^500)*(Y*(b+4*c)) := by
    calc
      _ = W*n*(4*U^500)*(Y*(b+4*c)) := by ac_rfl
      _ ≤ _ := by gcongr; norm_num
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul Y]
  have h0 : 0 ≤ R := zero_le_one.trans hr
  calc
    _ ≤ R^3*(R*R) := mul_le_mul small (mul_le_mul hy hc (by positivity) h0)
      (by positivity) (by positivity)
    _ = R^5 := by ring
    _ ≤ R^20 := pow_le_pow_right₀ hr (by decide)

end Q484.Main
#print axioms Q484.Main.jet_wave_budget
