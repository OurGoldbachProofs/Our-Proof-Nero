import Q484.ChartPhysical.PaperBudget
import Q484.ChartPhysical.Order

namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.TraceNext
open scoped Classical
set_option maxHeartbeats 1500000

theorem paperBoxBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n k d₀ : ℕ) (paper : Bool) {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let R := smoothR m
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      let J := sectionOrder paper m k
      let P := precision α m (deg j)
      let H := ⌈precision 0 m (deg j) * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N], 0 < ⌊R⌋₊ ∧ J ≤ m * ⌈R⌉₊^(k+65) ∧
      (Fintype.card (JetIndex l J × Multiplicative (FullGrid (Fin n) N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T) ∧
      (2*(m:ℝ)^2 + 1)^l * 2^H ≤ (2:ℝ)^(P*R^((d₀+8:ℕ):ℝ)) := by
  filter_upwards [signedBudget scale n k d₀ hα hT, paperBudget scale n k d₀ hα hT,
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hs hp hd hr
  intro m N R l J P H s bits nz
  refine ⟨Nat.floor_pos.mpr hr,sectionOrder_le paper m k,?_,?_⟩
  · cases paper
    · exact (@hs nz).1
    · exact (@hp nz).2.1
  · have hD : 1 ≤ (deg j:ℝ) := by exact_mod_cast hd
    have hprec : precision 0 m (deg j) ≤ P := by
      simp only [precision,mul_zero,Real.rpow_zero,mul_one]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow hD (by positivity : 0 ≤ 2*α))
    have hH : H ≤ ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right hprec
        (Real.rpow_nonneg (smoothR_pos m).le _))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hH)
      (by positivity : 0 ≤ (2*(m:ℝ)^2 + 1)^l)).trans (@hs nz).2

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperBoxBudget
