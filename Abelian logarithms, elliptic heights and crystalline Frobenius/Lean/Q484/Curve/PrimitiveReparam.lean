import Q484.Curve.RestrictAnalytic

namespace Q484.Curve
open Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

theorem ambientLogPrimitive_reparam {F L : Type} [Field F] [NontriviallyNormedField L]
    [Algebra F L] {A : AbelianVariety F} {E : VectorExtension A} {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace L V]
    {C : E.parameters (Fin d)} {y : L → E.ambientPoints L} {u v : L → L}
    {T : (Fin d → L) →ₗ[L] V} {c : V} {f : L → V}
    (h : ambientLogPrimitive E C (y ∘ u) T c f)
    (hu : u 0 = 0) (hv : v 0 = 0) (huv : u ∘ v =ᶠ[𝓝 0] id)
    (ha : AnalyticAt L f 0) (hb : AnalyticAt L v 0) :
    ∃ f' : L → V, ambientLogPrimitive E C y T c f' ∧ AnalyticAt L f' 0 ∧
      f' 0 = f 0 ∧ localIntegralTaylor f' = localIntegralTaylor (f ∘ v) := by
  have hp : ambientLogPrimitive E C (y ∘ (u ∘ v)) T c (f ∘ v) := by
    obtain ⟨exp,w,hc,h0,had,hd,he,hw,hw0,hi,hj,hf⟩ := h
    refine ⟨exp,w,hc,h0,had,hd,he,hw,hw0,hi,hj,?_⟩
    intro z
    simpa only [Function.comp_apply,hv,hu] using hf (v z)
  have hy : y ∘ (u ∘ v) =ᶠ[𝓝 0] y := by
    filter_upwards [huv] with z hz
    exact congrArg y hz
  obtain ⟨f',hp',ha',he,ht⟩ := ambientLogPrimitive_congr hp hy (ha.comp_of_eq hb hv)
  exact ⟨f',hp',ha',by simpa only [Function.comp_apply,hv] using he,ht⟩

end Q484.Curve
