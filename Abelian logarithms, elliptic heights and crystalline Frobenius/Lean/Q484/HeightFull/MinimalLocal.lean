import Q484.HeightFull.StrictOrbit
import Q484.HeightFull.MinimalInertia

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntermediateField
variable {K Ω I J : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem minimal_le_local (N : ℕ) (q : fieldRows G Ω)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (H : IntermediateField K Ω) (model : IntegralModelAt G B N q i p H) :
    columnMinimal K Ω G B N q ≤ H := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup H, mem_fixedField_iff]
  intro τ hτ
  obtain ⟨f,g⟩ := integral_model_fixes G B N q i p hi hex H model τ
    (fun z => (mem_fixingSubgroup_iff _ _).mp hτ _ z.property)
  exact columnMinimal_fixed G B N q τ f g x hx

end Q484.Height
