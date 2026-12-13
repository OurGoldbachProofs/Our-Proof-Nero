import Mathlib
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace SymHolder
theorem uniform_selection {Q : Type*} [MetricSpace Q] [SecondCountableTopology Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ]
    {A : Set Q} (hA : MeasurableSet A) (hpos : μ A ≠ 0) (ε : ℝ≥0∞)
    (h : ∀ᵐ x ∂μ.restrict A, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      μ (ball x r \ A) ≤ ε * μ (ball x r)) :
    ∃ S : Set Q, MeasurableSet S ∧ S ⊆ A ∧ μ S ≠ 0 ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ →
        μ (ball x r \ A) ≤ ε * μ (ball x r) := by
  let S (t : ℚ) := A ∩ {x | ∀ r : ℚ, 0 < (r : ℝ) → r < t →
      μ (ball x r \ A) ≤ ε * μ (ball x r)}
  have ms (t : ℚ) : MeasurableSet (S t) := by
    apply hA.inter
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
    have hb : MeasurableSet {z : Q × Q | z.2 ∈ ball z.1 (r : ℝ)} :=
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    have hd := hb.diff (measurable_snd hA)
    exact measurableSet_le (measurable_measure_prodMk_left hd) 
      (measurable_const.mul (measurable_measure_prodMk_left hb))
  have ex : ∃ t : ℚ, 0 < (t : ℝ) ∧ μ (S t) ≠ 0 := by
    by_contra! hn
    have ha : ∀ᵐ x ∂μ, x ∈ A → ∃ t : ℚ, 0 < (t : ℝ) ∧ x ∈ S t := by
      apply (ae_restrict_iff' hA).mp
      filter_upwards [h,ae_restrict_mem hA] with x hx xa
      obtain ⟨r,hr,bd⟩ := hx
      obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr
      exact ⟨q,hq,xa,fun i hi lt => bd i hi (lt_trans (by exact_mod_cast lt) hqr)⟩
    have he : ∀ᵐ x ∂μ, ∀ t : ℚ, 0 < (t : ℝ) → x ∉ S t :=
      ae_all_iff.mpr fun t => ae_all_iff.mpr fun ht => ae_iff.mpr (by simpa using hn t ht)
    apply hpos
    apply nonpos_iff_eq_zero.mp
    apply le_trans (b := μ ∅) _ (by simp)
    apply measure_mono_ae
    filter_upwards [ha,he] with x a e hx
    obtain ⟨t,ht,mem⟩ := a hx
    exact (e t ht mem).elim
  obtain ⟨t,ht,ne⟩ := ex
  refine ⟨S t,ms t,inter_subset_left,ne,t,ht,?_⟩
  intro x hx r hr hrt
  let I := {i : ℚ // 0 < (i : ℝ) ∧ (i : ℝ) < r}
  have eq : ball x r \ A = ⋃ i : I, (ball x (i.val : ℝ) \ A) := by
    ext y
    constructor
    · intro hy
      obtain ⟨q,hq,lt⟩ := exists_rat_btwn (mem_ball.mp hy.1)
      exact mem_iUnion.mpr ⟨⟨q,lt_of_le_of_lt dist_nonneg hq,lt⟩,mem_ball.mpr hq,hy.2⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact ⟨mem_ball.mpr (lt_trans (mem_ball.mp hi.1) i.property.2),hi.2⟩
  have dir : Directed (· ⊆ ·) (fun i : I => ball x (i.val : ℝ) \ A) := by
    intro i j
    rcases le_total (i.val : ℝ) j.val with le|le
    · exact ⟨j,sdiff_subset_sdiff_left (ball_subset_ball le),Subset.rfl⟩
    · exact ⟨i,Subset.rfl,sdiff_subset_sdiff_left (ball_subset_ball le)⟩
  rw [eq,dir.measure_iUnion]
  exact iSup_le fun i => (hx.2 i.val i.property.1 (by exact_mod_cast lt_trans i.property.2 hrt)).trans
    (mul_le_mul_of_nonneg_left (measure_mono (ball_subset_ball i.property.2.le)) (by positivity))
#print axioms uniform_selection
end SymHolder
