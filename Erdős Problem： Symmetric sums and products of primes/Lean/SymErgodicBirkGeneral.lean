import Mathlib
open Filter MeasureTheory Topology
namespace SymPrime
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {s : Set X}

private def high (T : X → X) (f : X → ℝ) : Set X :=
  {x | ∀ c : ℝ, ∃ n : ℕ, c < birkhoffSum T f n x}

private theorem high_meas (ht : Measurable T) {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet (high T f) := by
  have eq : high T f = ⋂ c : ℕ, ⋃ n : ℕ, {x | (c : ℝ) < birkhoffSum T f n x} := by
    ext x
    simp only [high, Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion]
    refine ⟨fun h c => h c, fun h c => ?_⟩
    obtain ⟨d,hd⟩ := exists_nat_gt c
    obtain ⟨n,hn⟩ := h d
    exact ⟨n,lt_trans hd hn⟩
  rw [eq]
  exact MeasurableSet.iInter fun c => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (measurable_birkhoffSum ht hf)

private theorem high_inv (f : X → ℝ) : T ⁻¹' high T f = high T f := by
  ext x
  constructor
  · intro h c
    obtain ⟨n,hn⟩ := h (c - f x)
    refine ⟨n+1,?_⟩
    rw [birkhoffSum_succ']
    simp only [Pi.add_apply,Function.comp_apply]
    linarith
  · intro h c
    obtain ⟨n,hn⟩ := h (max 0 (c + f x))
    cases n with
    | zero => simp [birkhoffSum] at hn
    | succ n =>
      have h' := (max_lt_iff.mp hn).2
      rw [birkhoffSum_succ'] at h'
      simp only [Pi.add_apply,Function.comp_apply] at h'
      exact ⟨n,by linarith⟩

private theorem high_int (hp : MeasurePreserving T μ μ) (hs : MeasurableSet s)
    (hi : T ⁻¹' s = s) {f : X → ℝ} (hf : Integrable f μ) (sub : s ⊆ high T f) :
    0 ≤ ∫ x in s, f x ∂μ := by
  have p := hp.restrict_preimage hs
  rw [hi] at p
  have z := setIntegral_birkhoffSumSup_nonneg _ p hf.integrableOn
  have h : s ⊆ {x | 0 < birkhoffSumSup T f x} := by
    intro x hx
    obtain ⟨n,hn⟩ := sub hx 0
    exact lt_of_lt_of_le (show (0:EReal) < (↑(birkhoffSum T f n x : ℝ) : EReal) by exact_mod_cast hn)
      (le_iSup (fun i => (↑(birkhoffSum T f i x : ℝ) : EReal)) n)
  have ae : {x | 0 < birkhoffSumSup T f x} =ᵐ[μ.restrict s] Set.univ := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ⟨fun _ => Set.mem_univ x,fun _ => h hx⟩
  rwa [Measure.restrict_congr_set ae,Measure.restrict_univ] at z

private theorem no_gap (hp : MeasurePreserving T μ μ) {f : X → ℝ} (hm : Measurable f)
    (hf : Integrable f μ) {a b : ℝ} (hab : a < b) :
    ∀ᵐ x ∂μ, ¬ (x ∈ high T ((fun _ => a) - f) ∧ x ∈ high T (f - fun _ => b)) := by
  let A := high T ((fun _ => a) - f) ∩ high T (f - fun _ => b)
  have hA : MeasurableSet A := (high_meas hp.measurable (measurable_const.sub hm)).inter
    (high_meas hp.measurable (hm.sub measurable_const))
  have inv : T ⁻¹' A = A := by simp only [A,Set.preimage_inter,high_inv]
  have l := high_int hp hA inv ((integrable_const a).sub hf) Set.inter_subset_left
  have r := high_int hp hA inv (hf.sub (integrable_const b)) Set.inter_subset_right
  simp only [Pi.sub_apply,integral_sub (integrable_const a) hf.integrableOn,
    integral_sub hf.integrableOn (integrable_const b),integral_const,smul_eq_mul] at l r
  rw [ae_iff]
  simp only [not_not]
  change μ A = 0
  by_contra hn
  have pos : 0 < (μ.restrict A).real Set.univ :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (by rw [Ne,measureReal_eq_zero_iff,Measure.restrict_apply_univ]; exact hn))
  linarith [mul_lt_mul_of_pos_left hab pos]

theorem birkGeneral (hp : MeasurePreserving T μ μ) (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, Tendsto (fun n => birkhoffAverage ℝ T
        (s.indicator (fun _ => (1 : ℝ))) n x) atTop (𝓝 c) := by
  let f := s.indicator (fun _ => (1 : ℝ))
  have hm : Measurable f := measurable_const.indicator hs
  have hf : Integrable f μ := (integrable_const _).indicator hs
  have H : ∀ᵐ x ∂μ, ∀ a b : ℚ, (a:ℝ) < b →
      ¬ (x ∈ high T ((fun _ => (a:ℝ)) - f) ∧ x ∈ high T (f - fun _ => (b:ℝ))) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases h : (a:ℝ) < b
    · exact (no_gap hp hm hf h).mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [H] with x hx
  let u := fun n : ℕ => birkhoffAverage ℝ T f n x
  have eq (n : ℕ) : u n = birkhoffSum T f n x / n := by
    simp [u,birkhoffAverage,div_eq_inv_mul]
  have lo : IsBoundedUnder (· ≥ ·) atTop u := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    apply Eventually.of_forall
    intro n
    rw [eq]
    exact div_nonneg (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
  have hi : IsBoundedUnder (· ≤ ·) atTop u := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [eq,div_le_iff₀ (by positivity : (0:ℝ) < n),one_mul]
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := by
        unfold birkhoffSum
        apply Finset.sum_le_sum
        intro i _
        simp only [f,Set.indicator]
        split <;> norm_num
      _ = _ := by simp
  refine ⟨limsup u atTop,tendsto_of_liminf_eq_limsup ?_ rfl hi lo⟩
  apply (liminf_le_limsup hi lo).eq_of_not_lt
  intro gap
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn gap
  obtain ⟨b,hab,hb⟩ := exists_rat_btwn ha'
  apply hx a b hab
  constructor
  · intro c
    obtain ⟨z,hz,hza⟩ := exists_between ha
    obtain ⟨n,hn,hlarge,hpos⟩ := ((frequently_lt_of_liminf_lt hi.isCoboundedUnder_ge hz).and_eventually
      ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c / (a-z)))).and
        (eventually_gt_atTop (0:ℕ)))).exists
    rw [eq,div_lt_iff₀ (by positivity : (0:ℝ) < n)] at hn
    refine ⟨n,?_⟩
    rw [birkhoffSum_sub,Pi.sub_apply,Pi.sub_apply,birkhoffSum_const,Pi.smul_apply,nsmul_eq_mul]
    linarith [(div_lt_iff₀ (sub_pos.mpr hza)).mp hlarge]
  · intro c
    obtain ⟨z,hbz,hz⟩ := exists_between hb
    obtain ⟨n,hn,hlarge,hpos⟩ := ((frequently_lt_of_lt_limsup lo.isCoboundedUnder_le hz).and_eventually
      ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c / (z-b)))).and
        (eventually_gt_atTop (0:ℕ)))).exists
    rw [eq,lt_div_iff₀ (by positivity : (0:ℝ) < n)] at hn
    refine ⟨n,?_⟩
    rw [birkhoffSum_sub,Pi.sub_apply,Pi.sub_apply,birkhoffSum_const,Pi.smul_apply,nsmul_eq_mul]
    linarith [(div_lt_iff₀ (sub_pos.mpr hbz)).mp hlarge]

#print axioms birkGeneral
end SymPrime

