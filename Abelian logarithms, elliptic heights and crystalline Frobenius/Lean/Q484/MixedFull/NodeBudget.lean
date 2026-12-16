import Q484.ChartPhysical.PaperBoxBudget
import Q484.MovingCompare.Spaces

namespace Q484.Mixed
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.TraceNext
open Q484.ChartPhysical Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1500000

theorem nodeBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n k d₀ : ℕ) (E accuracy C : ℝ)
    (hT : 0 ≤ max (E+3) accuracy + 4) (hC : ((d₀+8:ℕ):ℝ) ≤ C) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let R := smoothR m
      let d := Fintype.card (Fin 1 × Letter (Fin n))
      let P := (m:ℝ)*(deg j:ℝ)^(2*exponent d k)
      let H := ⌈precision 0 m (deg j) * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let T := max (E+3) accuracy + 4
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N],
      (Fintype.card (JetIndex d (jetOrder m) × Multiplicative (FullGrid (Fin n) N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*R^T)) ∧
      (2*(m:ℝ)^2 + 1)^d * 2^H ≤ (2:ℝ)^(P*R^C) := by
  have hα : 0 ≤ exponent (Fintype.card (Fin 1 × Letter (Fin n))) k := by
    unfold exponent
    positivity
  filter_upwards [paperBoxBudget scale n k d₀ true hα hT,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j h hr
  intro m N R d P H s T bits nz
  obtain ⟨_, _, he, hw⟩ := @h nz
  constructor
  · rw [← neg_mul]
    exact he
  · have hp : 0 ≤ P := by unfold P; positivity
    exact hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hC) hp))

theorem nodeBudgetFull {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n k d₀ : ℕ) (E accuracy C : ℝ)
    (hT : 0 ≤ max (E+3) accuracy + 4) (hC : ((d₀+8:ℕ):ℝ) ≤ C) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let R := smoothR m
      let d := Fintype.card (Fin 1 × Letter (Fin n))
      let P := (m:ℝ)*(deg j:ℝ)^(2*exponent d k)
      let H := ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let T := max (E+3) accuracy + 4
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N],
      (Fintype.card (JetIndex d (jetOrder m) × Multiplicative (FullGrid (Fin n) N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*R^T)) ∧
      (2*(m:ℝ)^2 + 1)^d * 2^H ≤ (2:ℝ)^(P*R^C) := by
  have hα : 0 ≤ exponent (Fintype.card (Fin 1 × Letter (Fin n))) k := by
    unfold exponent
    positivity
  filter_upwards [nodeBudget scale n k d₀ E accuracy C hT hC, signedBudget scale n k d₀ hα hT,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j h hs hr
  intro m N R d P H s T bits nz
  have hp : 0 ≤ P := by unfold P; positivity
  exact ⟨(@h nz).1, (@hs nz).2.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hC) hp))⟩
end Q484.Mixed
