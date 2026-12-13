import Mathlib
open MeasureTheory Filter
namespace Sym.Average
noncomputable section
variable {Ω K : Type*} [MeasurableSpace Ω] [m : MeasurableSpace K] (P : Measure Ω)

theorem choose_projection (z : Ω → K) (u : Ω → ℝ) :
    ∃ h : K → ℝ, StronglyMeasurable h ∧ P[u | m.comap z] = h ∘ z :=
  stronglyMeasurable_condExp.exists_eq_measurable_comp

def project (z : Ω → K) (u : Ω → ℝ) (M : ℝ) (y : K) : ℝ :=
  max (-M) (min M ((choose_projection P z u).choose y))

theorem project_measurable (z : Ω → K) (u : Ω → ℝ) (M : ℝ) :
    Measurable (project P z u M) :=
  measurable_const.max (measurable_const.min (choose_projection P z u).choose_spec.1.measurable)

theorem project_bound (z : Ω → K) (u : Ω → ℝ) {M : ℝ} (hM : 0 ≤ M) (y : K) :
    |project P z u M y| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

variable [IsFiniteMeasure P] {z : Ω → K} {μ : Measure K} {u : Ω → ℝ} {M : ℝ}

theorem project_ae (hz : MeasurePreserving z P μ) (hu : Measurable u)
    (bound : ∀ x, |u x| ≤ M) :
    P[u | m.comap z] =ᵐ[P] (project P z u M) ∘ z := by
  have hi : Integrable u P :=
    (integrable_const (μ := P) M).mono hu.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using (bound x).trans (le_abs_self M))
  have hm : m.comap z ≤ _ := hz.measurable.comap_le
  have lo := condExp_mono (m := m.comap z) (integrable_const (-M)) hi
    (Eventually.of_forall fun x => (abs_le.mp (bound x)).1)
  have up := condExp_mono (m := m.comap z) hi (integrable_const M)
    (Eventually.of_forall fun x => (abs_le.mp (bound x)).2)
  rw [condExp_const hm] at lo up
  filter_upwards [lo,up] with x hx hy
  simp only [Function.comp_apply,project]
  have eq : (choose_projection P z u).choose (z x) = P[u | m.comap z] x :=
    (congrFun (choose_projection P z u).choose_spec.2 x).symm
  rw [eq,min_eq_right hy,max_eq_right hx]

theorem project_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hz : MeasurePreserving z P μ) (hu : Measurable u) (bound : ∀ x, |u x| ≤ M)
    (f : K → E) (hf : StronglyMeasurable f) (hi : Integrable f μ) :
    (∫ x, u x • f (z x) ∂P) = ∫ x, project P z u M (z x) • f (z x) ∂P := by
  have hiu : Integrable u P :=
    (integrable_const (μ := P) M).mono hu.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using (bound x).trans (le_abs_self M))
  have hif : Integrable (f ∘ z) P := hz.integrable_comp_of_integrable hi
  have hprod : Integrable (u • (f ∘ z)) P := by
    refine (hif.norm.const_mul M).mono ((hu.stronglyMeasurable.smul
      (hf.comp_measurable hz.measurable)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      change ‖u x • f (z x)‖ ≤ ‖M * ‖f (z x)‖‖
      rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (bound x) (norm_nonneg (f (z x)))).trans (le_abs_self _)
  have hfm : Measurable[m.comap z] z := fun s hs => ⟨s, hs, rfl⟩
  have h := condExp_smul_of_aestronglyMeasurable_right hiu hprod (hf.comp_measurable hfm).aestronglyMeasurable
  exact (integral_condExp (f := u • (f ∘ z)) hz.measurable.comap_le).symm.trans
    (integral_congr_ae (h.trans ((project_ae P hz hu bound).mono fun x hx => congrArg (fun r : ℝ => r • f (z x)) hx)))
theorem project_orthogonal (hz : MeasurePreserving z P μ) (hu : Measurable u)
    (bound : ∀ x, |u x| ≤ M) (b : K → ℂ) (hb : Measurable b) (hi : Integrable b μ) :
    (∫ x, (u x - project P z u M (z x)) • b (z x) ∂P) = 0 := by
  have aux (g : Ω → ℝ) (hg : Measurable g) (h : ∀ x, |g x| ≤ M) :
      Integrable (fun x => g x • b (z x)) P := by
    have hif : Integrable (b ∘ z) P := hz.integrable_comp_of_integrable hi
    refine (hif.norm.const_mul M).mono (hg.smul (hb.comp hz.measurable)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      change ‖g x • b (z x)‖ ≤ ‖M * ‖b (z x)‖‖
      rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (h x) (norm_nonneg (b (z x)))).trans (le_abs_self _)
  simp only [sub_smul]
  rw [integral_sub (aux u hu bound) (aux (fun x => project P z u M (z x)) ((project_measurable P z u M).comp hz.measurable)
    (fun x => project_bound P z u ((abs_nonneg _).trans (bound x)) (z x))),
    project_smul P hz hu bound b hb.stronglyMeasurable hi,sub_self]

variable [AddCommGroup K] [MeasurableAdd K]

theorem project_transfer (hz : MeasurePreserving z P μ)
    (u : Ω → ℝ) (hu : Measurable u) {U : ℝ} (bu : ∀ x, |u x| ≤ U)
    (v : Ω → ℝ) (hv : Measurable v) {V : ℝ} (bv : ∀ x, |v x| ≤ V)
    (w : Ω → ℝ) (hw : Measurable w) {W : ℝ} (bw : ∀ x, |w x| ≤ W)
    (T : ℤ → Ω → Ω) (a : K) (n : ℕ)
    (hm : ∀ᵐ x ∂P, z (T (-(n : ℤ)) x) = z x + (-(n : ℤ)) • a)
    (hp : ∀ᵐ x ∂P, z (T (n : ℤ) x) = z x + (n : ℤ) • a) :
    (∫ x, project P z u U (z (T (-(n : ℤ)) x)) * v x * project P z w W (z (T (n : ℤ) x)) ∂P) =
    ∫ y, project P z u U (y - n • a) * project P z v V y * project P z w W (y + n • a) ∂μ := by
  by_cases hn : Nonempty Ω
  · let x := Classical.choice hn
    let f := fun y : K => project P z u U (y - n • a) * project P z w W (y + n • a)
    have hf : Measurable f := by
      unfold f
      simp only [sub_eq_add_neg]
      exact ((project_measurable P z u U).comp (measurable_id.add_const _)).mul
        ((project_measurable P z w W).comp (measurable_id.add_const _))
    haveI : IsFiniteMeasure μ := hz.map_eq ▸ inferInstanceAs (IsFiniteMeasure (P.map z))
    have hi : Integrable f μ := by
      refine (integrable_const (μ := μ) (U*W)).mono hf.aestronglyMeasurable ?_
      exact Eventually.of_forall fun y => by
        simp only [f,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul ((project_bound P z u ((abs_nonneg _).trans (bu x)) _).trans (le_abs_self _))
          ((project_bound P z w ((abs_nonneg _).trans (bw x)) _).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _)
    refine Eq.trans ?_ ((project_smul P hz hv bv f hf.stronglyMeasurable hi).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hm,hp] with y hx hy
      simp only [hx,hy,neg_smul,natCast_zsmul,sub_eq_add_neg,f,smul_eq_mul]
      ring
    · have hfun : Measurable (fun y => project P z v V y * f y) := (project_measurable P z v V).mul hf
      rw [← hz.map_eq]
      refine Eq.trans (integral_map hz.measurable.aemeasurable hfun.aestronglyMeasurable).symm ?_
      exact integral_congr_ae (Eventually.of_forall fun y => by unfold f; ring)
  · haveI := not_nonempty_iff.mp hn
    have e : P = 0 := by ext S; rw [Set.eq_empty_of_isEmpty S]; simp
    have e' : μ = 0 := by rw [← hz.map_eq,e,Measure.map_zero]
    rw [e,e']
    simp
#print axioms project_orthogonal
#print axioms project_transfer
end
end Sym.Average
