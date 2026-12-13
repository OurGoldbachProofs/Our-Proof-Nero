import SymHolderDensityUniform
open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace SymHolder
variable {Q : Type*} [MetricSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hd : ∀ x : Q, ∀ r : ℝ, 0 < r → μ (ball x (4*r)) ≤ C * μ (ball x r))

include hd hC in
theorem double_inst : IsUnifLocDoublingMeasure μ := by
  refine ⟨C.toNNReal, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr x
  change 0 < r at hr
  rw [ENNReal.coe_toNNReal hC]
  exact (measure_mono (closedBall_subset_ball (by linarith : 2*r < 4*r))).trans
    ((hd x r hr).trans (mul_le_mul_right (measure_mono ball_subset_closedBall) _))

include hd hC in
theorem density_core {A : Set Q} (hA : MeasurableSet A) :
    ∃ D : Set Q, MeasurableSet D ∧ D ⊆ A ∧ μ (A \ D) = 0 ∧
      ∀ x ∈ D, Tendsto (fun r => μ (ball x r \ A) / μ (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let := double_inst μ hC hd
  let good := {x : Q | Tendsto (fun r => μ (ball x r \ A) / μ (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0)}
  have almost : ∀ᵐ x ∂μ.restrict A, x ∈ good := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ A 0] with x hx
    have h := hx (fun _ : ℝ => x) id (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) from tendsto_id) (by simp)
    have hc := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at hc
    have hlim := ENNReal.Tendsto.mul_const hc (Or.inr hC)
    rw [zero_mul] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun r => bot_le
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have b := (measure_ball_pos μ x hr).ne'
    have c := (measure_closedBall_pos μ x hr).ne'
    have eq : μ (closedBall x r \ A) / μ (closedBall x r) =
        1 - μ (A ∩ closedBall x r) / μ (closedBall x r) := by
      have s : closedBall x r \ A = closedBall x r \ (A ∩ closedBall x r) := by ext; simp
      rw [s, measure_sdiff inter_subset_right (hA.inter measurableSet_closedBall).nullMeasurableSet
        (measure_ne_top _ _), ENNReal.sub_div (fun _ _ => c), ENNReal.div_self c (measure_ne_top _ _)]
    simp only [id_eq, ← eq]
    rw [ENNReal.div_le_iff b (measure_ne_top _ _), mul_assoc]
    have d : μ (closedBall x r) ≤ C * μ (ball x r) :=
      (measure_mono (closedBall_subset_ball (by linarith : r < 4*r))).trans (hd x r hr)
    exact (measure_mono (show ball x r \ A ⊆ closedBall x r \ A from fun _ hz => ⟨ball_subset_closedBall hz.1,hz.2⟩)).trans
      ((ENNReal.div_mul_cancel c (measure_ne_top _ _)).symm.le.trans (mul_le_mul_right d _))
  have hn : μ (A \ good) = 0 := by
    rw [ae_restrict_iff' hA, ae_iff] at almost
    simpa [Set.sdiff_eq, Set.inter_def] using almost
  refine ⟨A \ toMeasurable μ (A \ good), hA.inter (measurableSet_toMeasurable μ (A \ good)).compl,
    sdiff_subset, measure_mono_null ?_ ((measure_toMeasurable (μ := μ) _).trans hn), ?_⟩
  · exact fun x hx => Classical.byContradiction fun h => hx.2 ⟨hx.1,h⟩
  · exact fun x hx => show x ∈ good from Classical.byContradiction fun h =>
      hx.2 (subset_toMeasurable μ _ ⟨hx.1,h⟩)
#print axioms density_core
include hd hC in
theorem density {A : Set Q} (hA : MeasurableSet A) (hpos : μ A ≠ 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ S : Set Q, MeasurableSet S ∧ S ⊆ A ∧ μ S ≠ 0 ∧
      (∀ x ∈ S, Tendsto (fun r => μ (ball x r \ A) / μ (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ →
        μ (ball x r \ A) ≤ ε * μ (ball x r) := by
  obtain ⟨D,hD,dA,hnull,hden⟩ := density_core μ hC hd hA
  have almost : ∀ᵐ x ∂μ.restrict A, x ∈ D := by
    rw [ae_restrict_iff' hA, ae_iff]
    simpa [sdiff_eq, Set.inter_def] using hnull
  obtain ⟨S,hS,sA,spos,hb⟩ := uniform_selection μ hA hpos ε (by
    filter_upwards [almost] with x hx
    obtain ⟨r₀,h₀,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hden x hx).eventually (gt_mem_nhds hε))
    refine ⟨r₀,h₀,fun r hr hr₀ => ?_⟩
    exact (ENNReal.div_le_iff (measure_ball_pos μ x hr).ne' (measure_ne_top _ _)).mp
      (le_of_lt (H ⟨hr,hr₀⟩)))
  refine ⟨S ∩ D,hS.inter hD,inter_subset_left.trans sA,?_,fun x hx => hden x hx.2,?_⟩
  · have hn : μ (S \ D) = 0 := measure_mono_null (show S \ D ⊆ A \ D from fun x hx => ⟨sA hx.1,hx.2⟩) hnull
    have eq := measure_inter_add_sdiff (μ := μ) S hD
    rw [hn, add_zero] at eq
    rwa [eq]
  · obtain ⟨r₀,h₀,H⟩ := hb
    exact ⟨r₀,h₀,fun x hx => H x hx.1⟩
#print axioms density
end SymHolder
