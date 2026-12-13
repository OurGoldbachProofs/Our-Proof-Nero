import SymTransferShift
import SymErgodicBirkSets
open MeasureTheory Filter SymPrime
open scoped Classical ENNReal
namespace SymTransfer
noncomputable section

theorem measurableBad (R : Set ℕ) (σ B : ℝ) :
    MeasurableSet {ω | bad R σ B ω} := by
  simp only [bad,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro N
  simp only [Finset.sum_filter]
  apply measurableSet_le _ measurable_const
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (by fun_prop))

set_option maxHeartbeats 1500000 in
theorem ae_large {μ : Measure Ω} [IsProbabilityMeasure μ] (he : Ergodic (shift 1) μ)
    (mon : ∀ᵐ ω ∂μ, Monotone ω ∧ ω 0 = 0)
    {R : Set ℕ} (hr : Bohr R) {σ B : ℝ} (hs : σ=1 ∨ σ=-1)
    (pos : 0 < μ.real {ω|bad R σ B ω}) :
    ∀ᵐ ω ∂μ, ∃ m : ℕ, (∑' n : ℕ, if 0<n ∧ 2*(m:ℝ) < σ*(ω n+ω (-↑n)) then (n:ℝ≥0∞)⁻¹ else 0) < ∞ := by
  obtain ⟨C,hc⟩ := syndetic hr
  filter_upwards [visits he (measurableBad _ _ _) pos,mon] with ω hv hm
  obtain ⟨j,hj,hb⟩ : ∃ j : ℤ, (C:ℝ) ≤ σ*j ∧ bad R σ B (shift j ω) := by
    rcases hs with rfl|rfl
    · obtain ⟨j,hj,hb⟩ := (hv C).1
      exact ⟨j,by simpa using hj,hb⟩
    · obtain ⟨j,hj,hb⟩ := (hv C).2
      exact ⟨-(j:ℤ),by simpa using hj,hb⟩
  obtain ⟨m,h⟩ := exists_nat_gt |ω j|
  exact ⟨m,shift_finite (ω := ω) (B := B) (M := (m:ℝ)) hc hs hm.1 hm.2 ⟨j,hj,h.le,hb⟩⟩
#print axioms ae_large
end
end SymTransfer
