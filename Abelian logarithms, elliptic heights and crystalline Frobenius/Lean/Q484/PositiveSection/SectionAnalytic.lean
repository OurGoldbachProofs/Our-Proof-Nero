import Q484.PositiveSection.LocalSection
import Q484.PositiveSection.Holomorphic
import Q484.Geometry.KernelAnalytic

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Arch Q484.Local
attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
variable {K B : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

theorem section_character_analytic (hexp : complexExponential E exp)
    (onto : Function.Surjective exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (s : specFamilySource K B ⟶ E.total)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W → B →ₐ[K] ℂ) (_hc : ∀ b, Continuous (fun z => φ z b))
    (ha : ∀ b, AnalyticAt ℂ (fun z => φ z b) 0) (m : Fin n → ℤ) :
    AnalyticAt ℂ (fun z => character e exp m (Additive.ofMul (specFamily (φ z) ≫ s))) 0 := by
  exact local_section_character_analytic hexp onto C good e ker s φ ha m

end Q484.PositiveSection
