import Mathlib
open MeasureTheory Filter Topology
namespace Sym.Average
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

private theorem translation {u : K → ℝ} (hu : Integrable u μ) (a : K) :
    Continuous (fun h : K => ∫ z, ‖u (z+h) - u (z+a)‖ ∂μ) := by
  let g : K → C(K,K) := fun h => ⟨fun z => z+h, by fun_prop⟩
  have cg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : K × K => x.2+x.1)
    fun_prop
  have mp : ∀ h, MeasurePreserving (g h) μ μ := fun h => measurePreserving_add_right μ h
  let F := fun h => Lp.compMeasurePreserving (g h) (mp h) (hu.toL1 u)
  have c : Continuous F := continuous_const.compMeasurePreservingLp cg mp (by simp)
  have ae (h : K) : ⇑(F h) =ᵐ[μ] fun z => u (z+h) :=
    (Lp.coeFn_compMeasurePreserving (hu.toL1 u) (mp h)).trans
      ((mp h).quasiMeasurePreserving.ae_eq_comp (hu.coeFn_toL1))
  refine (c.sub (continuous_const (y := F a))).norm.congr ?_
  intro h
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (F h) (F a), ae h, ae a] with z hz h1 h2
  rw [Pi.sub_apply,hz]; simp [h1,h2]

theorem correlation_continuous {u v w : K → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) {B : ℝ} (bu : ∀ x, ‖u x‖ ≤ B) (bv : ∀ x, ‖v x‖ ≤ B)
    (bw : ∀ x, ‖w x‖ ≤ B) :
    Continuous (fun h : K => ∫ z, u (z-h) * v z * w (z+h) ∂μ) := by
  have bn := (norm_nonneg _).trans (bu 0)
  have iu (h : K) : Integrable (fun z => u (z-h)) μ :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) B (Eventually.of_forall fun z => bu _)
  have iw (h : K) : Integrable (fun z => w (z+h)) μ :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) B (Eventually.of_forall fun z => bw _)
  have prod (h : K) : Integrable (fun z => u (z-h) * v z * w (z+h)) μ := by
    apply Integrable.of_bound (by fun_prop) (B*B*B)
    filter_upwards with z
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (bu _) (bv _) (norm_nonneg _) bn) (bw _) (norm_nonneg _) (by positivity)
  rw [continuous_iff_continuousAt]
  intro a
  have cu : Continuous (fun h : K => ∫ z, ‖u (z-h) - u (z-a)‖ ∂μ) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (translation μ (u := u) (by simpa using iu 0) (-a)).comp continuous_neg
  have cw := translation μ (u := w) (by simpa using iw 0) a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have tend : Tendsto (fun h : K => ((∫ z, ‖u (z-h) - u (z-a)‖ ∂μ) +
      (∫ z, ‖w (z+h) - w (z+a)‖ ∂μ)) * (B*B)) (𝓝 a) (𝓝 0) := by
    simpa [Pi.mul_def,Pi.add_def] using ((cu.add cw).mul (continuous_const (y := B*B))).tendsto a
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ tend
  intro h
  dsimp only
  have du : Integrable (fun z => ‖u (z-h)-u (z-a)‖) μ := ((iu h).sub (iu a)).norm
  have dw : Integrable (fun z => ‖w (z+h)-w (z+a)‖) μ := ((iw h).sub (iw a)).norm
  rw [← integral_sub (prod h) (prod a),
    ← integral_add du dw, ← integral_mul_const]
  apply norm_integral_le_of_norm_le
  · exact ((((iu h).sub (iu a)).norm.add ((iw h).sub (iw a)).norm).mul_const _)
  filter_upwards with z
  rw [show u (z-h)*v z*w (z+h)-u (z-a)*v z*w (z+a) =
    (u (z-h)-u (z-a))*(v z*w (z+h)) + (w (z+h)-w (z+a))*(u (z-a)*v z) by ring, add_mul]
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (bv _) (bw _) (norm_nonneg _) bn) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul (bu _) (bv _) (norm_nonneg _) bn) (norm_nonneg _))
#print axioms correlation_continuous
end Sym.Average
