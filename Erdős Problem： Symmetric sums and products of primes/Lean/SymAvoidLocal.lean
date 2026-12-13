import SymDefs
import SymStationaryApply
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymPrime

theorem local_proportion {s : Set ℕ} {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {μ : ProbabilityMeasure Ω} (conv : Tendsto (fun n => empirical (u n)) atTop (𝓝 μ))
    (ae : ∀ᵐ ω ∂(μ : Measure Ω), localEvent s ω) :
    Tendsto (fun n => proportion s (u n)) atTop (𝓝 1) := by
  let A := fun m : ℕ => interior {ω : Ω | ∀ N ≥ m, ∀ k ∈ Finset.Ico N (2*N),
      sample N k = ω → k ∈ s}
  have inc : Monotone A := fun _ _ h => interior_mono (fun _ hw N hN => hw N (h.trans hN))
  have full : (μ : Measure Ω) (⋃ m, A m) = 1 := by
    have all : ∀ᵐ ω ∂(μ : Measure Ω), ω ∈ ⋃ m, A m := by
      filter_upwards [ae] with ω hw
      obtain ⟨U,hu,ev⟩ := hw
      obtain ⟨m,hm⟩ := eventually_atTop.1 ev
      refine Set.mem_iUnion.mpr ⟨m,mem_interior_iff_mem_nhds.mpr (mem_of_superset hu ?_)⟩
      intro x hx N hN k hk e
      exact hm N hN k hk (e.symm ▸ hx)
    exact (measure_congr (show (⋃ m, A m) =ᵐ[(μ : Measure Ω)] Set.univ by
      filter_upwards [all] with ω hw using ⟨fun _ => Set.mem_univ _,fun _ => hw⟩)).trans
        (by simp)
  rw [inc.measure_iUnion] at full
  apply tendsto_order.2
  constructor
  · intro a ha
    have lt : ENNReal.ofReal a < (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ha
    rw [← full] at lt
    obtain ⟨m,hm⟩ := lt_iSup_iff.mp lt
    have lim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv
      (show IsOpen (A m) from isOpen_interior)
    filter_upwards [eventually_lt_of_lt_liminf (hm.trans_le lim),
      hu.eventually (eventually_ge_atTop m),hu.eventually (eventually_gt_atTop 0)] with n hn hN hpos
    have lb : a < (empirical (u n) : Measure Ω).real (A m) := by
      by_cases pos : 0 ≤ a
      · exact (ENNReal.ofReal_lt_iff_lt_toReal pos (measure_ne_top _ _)).mp hn
      · exact (lt_of_not_ge pos).trans_le measureReal_nonneg
    rw [empirical_apply hpos isOpen_interior.measurableSet] at lb
    apply lb.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro k hk
    obtain ⟨inN,inA⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨inN,interior_subset inA _ hN k inN rfl⟩
  · intro a ha
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    refine lt_of_le_of_lt ?_ ha
    apply (div_le_one (by positivity : (0:ℝ) < u n)).mpr
    apply Nat.cast_le.mpr
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
#print axioms local_proportion
end SymPrime
