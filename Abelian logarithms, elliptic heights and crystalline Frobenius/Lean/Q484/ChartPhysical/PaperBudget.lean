import Q484.ChartPhysical.SignedBudget
import Q484.TraceNext.DimensionPaper

namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.Smooth Q484.Readout Q484.Main Q484.TraceNext
open scoped Classical
set_option maxHeartbeats 1500000

theorem paperBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (n k d₀ : ℕ) {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) :
    ∀ᶠ j in atTop,
      let m := seq j
      let N := m^k
      let R := smoothR m
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      let J := jetOrder m
      let P := precision α m (deg j)
      let H := ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let bits := ⌈P * R ^ (s + T + (k:ℝ) + 70)⌉₊
      ∀ [NeZero N], J ≤ m * ⌈R⌉₊^(k+65) ∧
      (Fintype.card (JetIndex l J × Multiplicative (FullGrid (Fin n) N)) : ℝ) *
        (1/2:ℝ)^bits ≤ (2:ℝ)^(-P*R^T) ∧
      (2*(m:ℝ)^2 + 1)^l * 2^H ≤ (2:ℝ)^(P*R^((d₀+8:ℕ):ℝ)) := by
  filter_upwards [signedBudget scale n k d₀ hα hT,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hb hr
  intro m N R l J P H s bits nz
  have hj : J ≤ m * ⌈R⌉₊^(k+65) := (paper_jet_orders m k hr).2
  obtain ⟨herr,hmass⟩ := @hb nz
  refine ⟨hj,le_trans ?_ herr,hmass⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [Fintype.card_prod,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _
    (jet_order_embedding l hj).injective)

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperBudget

