import Q484.Curve.TranslatedDerivative

namespace Q484.Curve
open Q484.Geometry Filter Topology AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

theorem translated_exp_deriv {G V L : Type*} [AddCommGroup G]
    [NontriviallyNormedField L] [NormedAddCommGroup V] [NormedSpace L V] [CompleteSpace V]
    (exp : V → G) (t : G → V)
    (ha : ∀ᶠ z in 𝓝 (0 : V × V), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hd : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L V) 0)
    (x : L → G) (f : L → V) (hf : AnalyticAt L f 0) (h0 : f 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, exp (f z) = x z - x 0) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (fun y => t (x y - x z)) (deriv f z) z := by
  have ht : Tendsto (fun z => ((0 : V), f z)) (𝓝 0) (𝓝 0) := by
    exact tendsto_const_nhds.prodMk_nhds (by simpa [h0] using hf.continuousAt.tendsto)
  filter_upwards [hf.eventually_analyticAt, he.eventually_nhds, ht.eventually ha.eventually_nhds]
    with z hz hze hza
  have h : HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id L V) (f z - f z) := by
    rw [sub_self]; exact hd
  have hu : Tendsto (fun y => (f y - f z, f z)) (𝓝 z) (𝓝 (0, f z)) := by
    exact (show Tendsto (fun y => f y - f z) (𝓝 z) (𝓝 0) by
      simpa using hz.continuousAt.tendsto.sub (tendsto_const_nhds (x := f z))).prodMk_nhds tendsto_const_nhds
  apply (h.comp_hasDerivAt z (hz.differentiableAt.hasDerivAt.sub_const (f z))).congr_of_eventuallyEq
  filter_upwards [hu.eventually hza, hze] with y hy hye
  have hxy : exp (f y - f z) = x y - x z := by
    change exp (f y - f z + f z) = exp (f y - f z) + exp (f z) at hy
    rw [sub_add_cancel, hye, hze.self_of_nhds] at hy
    rw [← sub_eq_iff_eq_add.mpr hy]
    abel
  exact congrArg t hxy.symm

variable {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
  [CharZero L] [Algebra K L] {d : ℕ} {A : AbelianVariety K}

/-- A local primitive at an arbitrary ambient point uses the analytic
inverse of the normalized exponential on the whole ambient neighborhood. -/
def ambientLogPrimitive {V : Type*} [AddCommGroup V] [Module L V]
    (E : VectorExtension A) (C : E.parameters (Fin d)) (x : L → E.ambientPoints L)
    (T : (Fin d → L) →ₗ[L] V) (c : V) (f : L → V) : Prop :=
  ∃ (exp : (Fin d → L) → E.ambientPoints L) (w : (Fin d → L) → (Fin d → L)),
    ContinuousAt exp 0 ∧ exp 0 = 0 ∧
    (∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
    HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 ∧
    AnalyticAt L (E.ambientCoord C ∘ exp) 0 ∧ AnalyticAt L w 0 ∧ w 0 = 0 ∧
    (∀ᶠ y in 𝓝 0, exp (w (E.ambientCoord C y)) = y) ∧
    (∀ᶠ v in 𝓝 0, w (E.ambientCoord C (exp v)) = v) ∧
    ∀ z, f z = c + T (w (E.ambientCoord C (x z - x 0)))

set_option maxHeartbeats 1600000 in
theorem integral_primitive (E : VectorExtension A) (C : E.parameters (Fin d))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : E.goodParameters C)
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (x : L → E.ambientPoints L)
    (hc : Tendsto (fun z => x z - x 0) (𝓝 0) (𝓝 0))
    (hx : AnalyticAt L (fun z => E.ambientCoord C (x z - x 0)) 0) :
    ∃ f : L → (Fin d → L), AnalyticAt L f 0 ∧ f 0 = 0 ∧
      ambientLogPrimitive E C x LinearMap.id 0 f ∧
      (∀ᶠ z in 𝓝 0, ∀ y, restrictPoints E.total (fieldPointArrow K L) y = x z - x 0 →
        f z = log y) ∧
      ∀ᶠ z in 𝓝 0, HasDerivAt (fun y => E.ambientCoord C (x y - x z)) (deriv f z) z := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨exp, he, h0, ha, hd, han⟩ := E.local_exp_all p L C good
  obtain ⟨_, ultra, hp, integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hdom : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U := by
    refine ⟨{y | s (E.ambientCoord C y) = y}, hst, ?_⟩
    intro y hy z hz e
    exact Eq.trans (Eq.symm hy) ((congrArg s e).trans hz)
  have hnorm : ∀ y, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) y (log y) := by
    rw [show E.ambientCoord C ∘ i = E.parameterValues C from funext (E.ambientCoord_extend C)]
    exact hn
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hp integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hd log hnorm
  have hz : (E.ambientCoord C ∘ exp) 0 = 0 := by rw [Function.comp_apply,h0,ht0]
  have hs : HasStrictFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 := by
    rw [← hd.fderiv]; exact (han C).hasStrictFDerivAt
  obtain ⟨w, hw, hw0, hr, hright, hwA⟩ := inverse_coordinates hz hs
  obtain ⟨_,_,hl,_⟩ := chart_inverse_of_composite exp (E.ambientCoord C) w he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj hw hw0 hr
  let f := fun z => w (E.ambientCoord C (x z - x 0))
  have hf : AnalyticAt L f 0 := by
    exact (hwA (han C)).comp_of_eq hx (by rw [sub_self, ht0])
  have hf0 : f 0 = 0 := by simp [f, ht0, hw0]
  have hfe : ∀ᶠ z in 𝓝 0, exp (f z) = x z - x 0 := hc.eventually hl
  refine ⟨f,hf,hf0,?_,?_,translated_exp_deriv exp _ ha hd x f hf hf0 hfe⟩
  · exact ⟨exp,w,he,h0,ha,hd,han C,hwA (han C),hw0,hl,hright,fun z => (zero_add (f z)).symm⟩
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf0] using hf.continuousAt.tendsto
  filter_upwards [ht.eventually hv, hfe] with z hlog hze
  intro y hy
  exact (hlog y (hy.trans hze.symm)).symm

end
end Q484.Curve

