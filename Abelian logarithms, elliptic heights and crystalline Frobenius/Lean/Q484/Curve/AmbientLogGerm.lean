import Q484.Curve.PrimitiveUnique

namespace Q484.Curve
open Q484.Geometry Filter Topology AlgebraicGeometry
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
  [CharZero L] [Algebra K L] {d : ℕ} {A : AbelianVariety K}

def AmbientLogGerm (E : VectorExtension A) (C : E.parameters (Fin d))
    (H : E.ambientPoints L →+ (Fin d → L)) : Prop :=
  ∃ (exp : (Fin d → L) → E.ambientPoints L) (w : (Fin d → L) → (Fin d → L)),
    ContinuousAt exp 0 ∧ exp 0 = 0 ∧
    (∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
    HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 ∧
    AnalyticAt L (E.ambientCoord C ∘ exp) 0 ∧ AnalyticAt L w 0 ∧ w 0 = 0 ∧
    (∀ᶠ y in 𝓝 0, exp (w (E.ambientCoord C y)) = y) ∧
    (∀ᶠ v in 𝓝 0, w (E.ambientCoord C (exp v)) = v) ∧
    ∀ᶠ x in 𝓝 0, H x = w (E.ambientCoord C x)

theorem AmbientLogGerm.primitive {E : VectorExtension A} {C : E.parameters (Fin d)}
    {H : E.ambientPoints L →+ (Fin d → L)} (hH : AmbientLogGerm E C H)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : E.goodParameters C)
    {V : Type*} [AddCommGroup V] [Module L V] {x : L → E.ambientPoints L}
    {T : (Fin d → L) →ₗ[L] V} {f : L → V}
    (hx : Tendsto (fun z => x z - x 0) (𝓝 0) (𝓝 0))
    (hf : ambientLogPrimitive E C x T (T (H (x 0))) f) :
    f =ᶠ[𝓝 0] fun z => T (H (x z)) := by
  obtain ⟨a,u,_,ha,haa,hda,_,hu,hu0,ha',_,hf'⟩ := hf
  obtain ⟨b,v,_,hb,hbb,hdb,_,hv,hv0,hb',_,hg'⟩ := hH
  have he := ambient_inverse_unique p good ha hb haa hbb hda hdb hu hv hu0 hv0 ha' hb'
  filter_upwards [hx.eventually he,hx.eventually hg'] with z hz h
  simp only [Function.comp_apply] at hz
  rw [hf',hz,← h,map_sub,map_sub]
  abel

end Q484.Curve

