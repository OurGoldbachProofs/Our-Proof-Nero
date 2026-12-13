import SymErgodicBirkBase
open MeasureTheory Filter Topology
namespace SymPrime
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {f : X → ℝ}

theorem birkUpper (h : Ergodic T μ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ b : ℝ, (∫ y, f y ∂μ) < b →
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, f (T^[i] x)) / (n:ℝ) < b := by
  have one : ∀ q : ℚ, ∀ᵐ x ∂μ, (∫ y, f y ∂μ) < q →
      x ∉ unboundedSums T (fun y => f y - q) := by
    intro q
    by_cases lt : (∫ y, f y ∂μ) < q
    · let g : X → ℝ := fun y => f y - q
      have ig : Integrable g μ := hf.sub (integrable_const _)
      have nm : NullMeasurableSet (unboundedSums T g) μ := by
        unfold unboundedSums
        simp only [Set.ofPred_forall,Set.ofPred_exists]
        apply NullMeasurableSet.iInter
        intro m
        apply NullMeasurableSet.iUnion
        intro n
        apply nullMeasurableSet_lt aemeasurable_const
        unfold birkhoffSum
        exact Finset.aemeasurable_fun_sum _ fun i _ => ig.aemeasurable.comp_quasiMeasurePreserving
          (h.toMeasurePreserving.iterate i).quasiMeasurePreserving
      have inv : T ⁻¹' unboundedSums T g =ᵐ[μ] unboundedSums T g := by rw [unbounded_inv]
      rcases h.toPreErgodic.ae_mem_or_ae_notMem nm inv with all | no
      · have z := setIntegral_birkhoffSumSup_nonneg _ h.toMeasurePreserving ig
        have eq : {x | 0 < birkhoffSumSup T g x} =ᵐ[μ] Set.univ := by
          filter_upwards [all] with x hx
          exact ⟨fun _ => Set.mem_univ x,fun _ => unbounded_pos hx⟩
        rw [Measure.restrict_congr_set eq,Measure.restrict_univ] at z
        simp only [g,integral_sub hf (integrable_const _),integral_const,
          probReal_univ,one_smul] at z
        exact (not_lt.mpr (sub_nonneg.mp z) lt).elim
      · exact no.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hq => (lt hq).elim
  filter_upwards [ae_all_iff.mpr one] with x hx b hb
  obtain ⟨q,l,r⟩ := exists_rat_btwn hb
  have bound := hx q l
  simp only [unboundedSums,Set.mem_ofPred_eq,not_forall,not_exists,not_lt] at bound
  obtain ⟨m,hm⟩ := bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((m:ℝ)/(b-q))),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  apply (div_lt_iff₀ (by exact_mod_cast hp : 0 < (n:ℝ))).mpr
  have hh := hm n
  simp only [birkhoffSum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  nlinarith [(div_lt_iff₀ (sub_pos.mpr r)).mp hn]

theorem birk (h : Ergodic T μ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (T^[i] x)) / (n:ℝ))
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  filter_upwards [birkUpper h hf,birkUpper h hf.neg] with x upper lower
  apply tendsto_order.2
  refine ⟨?_,upper⟩
  intro b hb
  filter_upwards [lower (-b) (by simp only [Pi.neg_apply,integral_neg,neg_lt_neg_iff]; exact hb)] with n hn
  simpa [Finset.sum_neg_distrib,neg_div] using hn
#print axioms birk
end SymPrime
