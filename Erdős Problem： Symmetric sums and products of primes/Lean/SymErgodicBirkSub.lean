import SymErgodicBirkSets
open Filter MeasureTheory Topology
namespace SymPrime
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sublinear (h : Ergodic (shift 1) μ) (hz : ∀ᵐ ω ∂μ, ω 0 = 0)
    (hi : Integrable (fun ω : Ω => ω 1) μ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℤ in cofinite,
      |ω n - (∫ w : Ω, w 1 ∂μ)*n| ≤ ε * |(n:ℝ)| := by
  have back := shift_neg_ergodic h
  let g : Ω → ℝ := fun ω => ω 1
  have neg : (fun w : Ω => w (-1)) =ᵐ[μ] -(g ∘ shift (-1)) := by
    filter_upwards [hz] with w hw
    simp [g,shift,hw]
  have ig : Integrable g μ := hi
  have j : Integrable (fun w : Ω => w (-1)) μ :=
    ((back.toMeasurePreserving.integrable_comp ig.aestronglyMeasurable).mpr ig).neg.congr neg.symm
  have eq : (∫ w : Ω, w (-1) ∂μ) = -(∫ w : Ω, w 1 ∂μ) := by
    rw [integral_congr_ae neg]
    simp only [Pi.neg_apply,integral_neg]
    have mg : Measurable g := measurable_pi_apply 1
    have z := integral_map back.toMeasurePreserving.measurable.aemeasurable
      (mg.stronglyMeasurable.aestronglyMeasurable (μ := Measure.map (shift (-1)) μ))
    rw [back.toMeasurePreserving.map_eq] at z
    exact congrArg Neg.neg z.symm
  have b := birk back j
  rw [eq] at b
  filter_upwards [hz,birk h hi,b] with ω hw hp hn ε he
  have aux (a : ℤ) (m : ℝ)
      (hm : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ((shift a)^[i] ω) a) / (n:ℝ))
        atTop (𝓝 m)) :
      ∀ᶠ n : ℕ in atTop, |ω (n*a) - m*n| ≤ ε*n := by
    filter_upwards [hm.eventually (Metric.ball_mem_nhds _ he),eventually_gt_atTop 0] with n hmem hn
    have t : (∑ i ∈ Finset.range n, ((shift a)^[i] ω) a) = ω (n*a) := by
      clear hmem hn
      induction n with
      | zero => simp [hw]
      | succ n ih =>
        rw [Finset.sum_range_succ,ih,shift_iter_birk]
        simp [shift,hw,add_mul,add_comm]
    rw [Real.dist_eq,t] at hmem
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_sub' pos.ne',abs_div,abs_of_pos pos] at hmem
    simpa [mul_comm] using ((div_lt_iff₀ pos).mp hmem).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((aux 1 _ hp).and (aux (-1) _ hn))
  apply Filter.mem_cofinite.mpr
  apply (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset
  intro i hi
  by_contra outside
  have large : N ≤ i.natAbs := by simp only [Set.mem_Icc] at outside; omega
  have H := hN i.natAbs large
  apply hi
  by_cases nonneg : 0 ≤ i
  · have p : (0:ℝ) ≤ i := by exact_mod_cast nonneg
    simpa [Int.natCast_natAbs,abs_of_nonneg nonneg,abs_of_nonneg p] using H.1
  · have p : (i:ℝ) < 0 := by exact_mod_cast lt_of_not_ge nonneg
    simpa [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge nonneg),abs_of_neg p] using H.2
#print axioms sublinear
end SymPrime
