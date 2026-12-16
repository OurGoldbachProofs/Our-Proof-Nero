import Q484.Local.CoefficientHeight

namespace Q484.MovingCompare
open NumberField Q484.Local

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

theorem row_cut (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {T : ℝ} (hT : 0 < T) :
    ∃ bad : Finset I, (bad.card : ℝ) ≤ (∑ i, f i) / T ∧
      ∀ i ∉ bad, f i ≤ T := by
  classical
  let bad := Finset.univ.filter fun i => T < f i
  refine ⟨bad, (le_div_iff₀ hT).mpr ?_, ?_⟩
  · calc
      _ = ∑ _i ∈ bad, T := by simp
      _ ≤ ∑ i ∈ bad, f i := Finset.sum_le_sum fun i hi =>
        (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hf i)
  · intro i hi
    exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem row_cut_average (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {r : ℝ} (hr : 0 < r) :
    ∃ bad : Finset I, (bad.card : ℝ) ≤ r ∧ ∀ i ∉ bad, f i ≤ (∑ j, f j) / r := by
  classical
  by_cases hs : 0 < ∑ j, f j
  · obtain ⟨bad,hb,hg⟩ := row_cut f hf (div_pos hs hr)
    refine ⟨bad, hb.trans ?_, hg⟩
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hs.ne']
  · refine ⟨∅, by simpa using hr.le, fun i _ => ?_⟩
    have hi : f i ≤ ∑ j, f j := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
    exact (hi.trans (le_of_not_gt hs)).trans
      (div_nonneg (Finset.sum_nonneg fun j _ => hf j) hr.le)

theorem row_envelope_cut (family : I → K → Prop) {H r : ℝ}
    (h : ∀ i, jointEnvelope (family i) H) (hr : 0 < r) :
    ∃ (f : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ)
      (bad : FinitePlace K → Finset I) (bad' : InfinitePlace K → Finset I),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v, ((bad v).card : ℝ) ≤ r) ∧ (∀ v, ((bad' v).card : ℝ) ≤ r) ∧
      (∀ v i, i ∉ bad v → ∀ z, family i z → v z ≤ Real.exp (f v)) ∧
      (∀ v i, i ∉ bad' v → ∀ z, family i z → ‖v.embedding z‖ ≤ Real.exp (a v)) ∧
      ∀ s, coefficientCost s f a ≤ Fintype.card I * H / r := by
  classical
  unfold jointEnvelope at h
  choose b c hb hc hf ha hcost using h
  choose bad hbad hgood using fun v => row_cut_average (fun i => b i v) (fun i => hb i v) hr
  choose bad' hbad' hgood' using fun v => row_cut_average (fun i => c i v) (fun i => hc i v) hr
  refine ⟨fun v => (∑ i, b i v) / r, fun v => (∑ i, c i v) / r, bad, bad',
    fun v => div_nonneg (Finset.sum_nonneg fun i _ => hb i v) hr.le,
    fun v => div_nonneg (Finset.sum_nonneg fun i _ => hc i v) hr.le,
    hbad, hbad', ?_, ?_, ?_⟩
  · intro v i hi z hz
    exact (hf i v z hz).trans (Real.exp_le_exp.mpr (hgood v i hi))
  · intro v i hi z hz
    exact (ha i v z hz).trans (Real.exp_le_exp.mpr (hgood' v i hi))
  · intro s
    have hs : (∑ i, coefficientCost s (b i) (c i)) ≤ Fintype.card I * H := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i s)
    refine le_trans ?_ (div_le_div_of_nonneg_right hs hr.le)
    unfold coefficientCost
    rw [Finset.sum_add_distrib, add_div]
    apply le_of_eq
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      simp only [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => div_right_comm _ _ _
    · conv_rhs => rw [Finset.sum_comm]
      simp only [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

end Q484.MovingCompare
