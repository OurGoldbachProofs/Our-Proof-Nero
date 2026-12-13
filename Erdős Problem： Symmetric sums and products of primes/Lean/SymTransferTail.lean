import Mathlib
open Filter MeasureTheory
open scoped Classical ENNReal Topology
namespace SymTransfer
variable {X : Type*}

theorem freq_eventually (A : ℕ → Set X) (x : X) (K : ℕ) (hK : 0 < K)
    (h : (∑' n : ℕ, if x ∈ A n then (n : ℝ≥0∞)⁻¹ else 0) < ∞) :
    ∀ᶠ r : ℕ in atTop, ((Finset.Icc 1 r).filter (fun n => x ∈ A n)).card ≤ r / K := by
  let f (n : ℕ) := (if x ∈ A n then (n : ℝ≥0∞)⁻¹ else 0).toReal
  have hs : Summable f := ENNReal.summable_toReal h.ne
  have kp : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨s, small⟩ := summable_iff_vanishing.mp hs (Set.Iio (1/(2*(K:ℝ)))) (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (s.card * (2*K))] with r hr
  let t := (Finset.Icc 1 r).filter (fun n => x ∈ A n)
  have bound : ((t \ s).card : ℝ) ≤ r * (∑ n ∈ t \ s, f n) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _n ∈ t \ s, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun n hn => by
        obtain ⟨hi,ha⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1
        obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
        have np : (0:ℝ) < n := by exact_mod_cast a
        simp only [f,ite_eq_left ha,ENNReal.toReal_inv,ENNReal.toReal_natCast]
        rw [← div_eq_mul_inv,le_div_iff₀ np,one_mul]
        exact_mod_cast b
  have small' : ∑ n ∈ t \ s, f n < 1 / (2*(K:ℝ)) := small _ (Finset.sdiff_disjoint)
  have lim := (lt_div_iff₀ (by positivity : 0 < 2*(K:ℝ))).mp small'
  have cr : (s.card : ℝ) * (2 * K) ≤ r := by exact_mod_cast hr
  have ct : (t.card : ℝ) ≤ (t \ s).card + (s.card : ℝ) := by
    exact_mod_cast (show t.card ≤ (t \ s).card + s.card from by
      have := Finset.card_le_card (show t ⊆ (t \ s) ∪ s by intro n hn; simp; tauto)
      exact this.trans (Finset.card_union_le _ _))
  apply (Nat.le_div_iff_mul_le hK).mpr
  change t.card * K ≤ r
  have rt : 0 ≤ (r:ℝ) := by positivity
  have fin : (t.card:ℝ)*K ≤ r := by
    nlinarith [mul_le_mul_of_nonneg_right ct kp.le, mul_le_mul_of_nonneg_right bound kp.le,
      mul_le_mul_of_nonneg_left lim.le rt]
  exact_mod_cast fin

variable [MeasurableSpace X]
theorem freq_uniform (μ : Measure X) [IsFiniteMeasure μ] (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n)) (K : ℕ) (hK : 0 < K)
    (δ : ℝ≥0∞) (hδ : 0 < δ)
    (h : ∀ᵐ x ∂μ, (∑' n : ℕ, if x ∈ A n then (n : ℝ≥0∞)⁻¹ else 0) < ∞) :
    ∃ (N : ℕ) (G : Set X), MeasurableSet G ∧ μ Gᶜ < δ ∧
      ∀ x ∈ G, ∀ r ≥ N, ((Finset.Icc 1 r).filter (fun n => x ∈ A n)).card ≤ r / K := by
  let G (N : ℕ) := {x : X | ∀ r ≥ N, ((Finset.Icc 1 r).filter (fun n => x ∈ A n)).card ≤ r / K}
  have mg : ∀ N, MeasurableSet (G N) := by
    intro N
    simp only [G,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro r
    apply MeasurableSet.iInter
    intro _
    have m : Measurable (fun x => ∑ n ∈ Finset.Icc 1 r, if x ∈ A n then (1:ℕ) else 0) :=
      Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hA i) measurable_const measurable_const
    simp only [Finset.sum_boole, Nat.cast_id] at m
    exact measurableSet_le m measurable_const
  have mono : Antitone (fun N => (G N)ᶜ) :=
    fun _ _ h => Set.compl_subset_compl.mpr fun _ hx r hr => hx r (h.trans hr)
  have z : μ (⋂ N, (G N)ᶜ) = 0 := by
    refine measure_mono_null ?_ (show μ {x | ¬ ((∑' n : ℕ, if x ∈ A n then (n : ℝ≥0∞)⁻¹ else 0) < ∞)} = 0 from h)
    intro x hx hx'
    obtain ⟨N,hN⟩ := eventually_atTop.1 (freq_eventually A x K hK hx')
    exact (Set.mem_iInter.mp hx N) hN
  have t := tendsto_measure_iInter_atTop (s := fun N => (G N)ᶜ) (μ := μ) (fun N => (mg N).compl.nullMeasurableSet) mono ⟨0,measure_ne_top _ _⟩
  rw [z] at t
  obtain ⟨N,hN⟩ := (t.eventually (Iio_mem_nhds hδ)).exists
  exact ⟨N,G N,mg N,hN,fun _ hx => hx⟩
#print axioms freq_uniform
end SymTransfer
