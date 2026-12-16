import Q484.Geometry.AmbientT2
import Q484.Geometry.AmbientCompact
import Q484.Arch.AnalyticLift
import Q484.Geometry.AmbientKernel
import Q484.Arch.ExponentialCover
import Q484.Geometry.PoleLog
import Q484.PositiveSection.Transport

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch
attribute [local instance] VectorExtension.ambientTopology
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2400000

theorem extension_analytic (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (s : W → E.ambientPoints ℂ) (x : W) (hs : ContinuousAt s x)
    (han : AnalyticAt ℂ (fun y => E.ambientCoord C (s y - s x)) x) (m : Fin n → ℤ) :
    AnalyticAt ℂ (fun y => character e exp m (s y)) x := by
  letI := E.ambientT2Space ℂ
  letI := E.ambientLocallyCompactSpace (L := ℂ)
  obtain ⟨l, hl, he⟩ := hexp.analyticLift onto C good e s x hs han
  exact character_analytic e exp ker m s x l (fun i =>
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp hl) he
end Q484.PositiveSection

