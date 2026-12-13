import SymStationarySample
open MeasureTheory Filter Topology
namespace SymPrime
theorem sample_support {N : ℕ} (hN : 1 < N) (k : ℕ) :
    sample N k 0 = 0 ∧ Monotone (sample N k) := by
  constructor
  · simp [sample]
  intro i j hij
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN.le))
  apply sub_le_sub _ le_rfl
  unfold p
  exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (show ((k:ℤ)+i).toNat - 1 ≤ ((k:ℤ)+j).toNat - 1 by omega)

theorem support_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {μ : ProbabilityMeasure Ω} (hμ : Tendsto (fun n => empirical (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ ω ∂(μ : Measure Ω), ω 0 = 0 ∧ Monotone ω := by
  let S : Set Ω := {ω | ω 0 = 0 ∧ Monotone ω}
  have closed : IsClosed S := by
    have e : S = {ω : Ω | ω 0 = 0} ∩ ⋂ i : ℤ, ⋂ j : ℤ, ⋂ _ : i ≤ j, {ω : Ω | ω i ≤ ω j} := by
      ext ω
      simp [S, Monotone]
    rw [e]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply _) (continuous_apply _))
  have zero : ∀ᶠ n in atTop, (empirical (φ n) : Measure Ω) Sᶜ = 0 := by
    filter_upwards [hφ.eventually (eventually_gt_atTop 1)] with n hn
    rw [empirical_eq (by omega : 0 < φ n), sampleMeasure]
    have hs : ∀ k, sample (φ n) k ∈ S := sample_support hn
    simp [Measure.dirac_apply,closed.isOpen_compl.measurableSet,hs]
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ closed.isOpen_compl
  rw [liminf_congr zero, liminf_const] at h
  exact (ae_iff.mpr (nonpos_iff_eq_zero.mp h))

#print axioms support_limit
end SymPrime
