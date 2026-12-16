import Q484.Readout.CDKernel
import Q484.Mixed.ProductScheme

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry Q484.Mixed

variable {K : Type} [Field K] (A : AbelianVariety K) (Ω : Type) [Field Ω] [Algebra K Ω]

/-- Additive maps induced on geometric points by morphisms over the base. -/
def cdEndos : Set (productPoints A Unit Ω →+ productPoints A Unit Ω) :=
  {f | ∃ φ : productScheme A Unit ⟶ productScheme A Unit,
    ∀ y, productSchemePoints A Unit Ω (f y) = productSchemePoints A Unit Ω y ≫ φ}

theorem cdSecondProjection_mem : cdSecondProjection ∈ cdEndos A Ω := by
  refine ⟨Limits.prod.lift (1 : productScheme A Unit ⟶ A.variety) Limits.prod.snd, ?_⟩
  intro y
  change Limits.prod.lift (1 : algebraSpec K Ω ⟶ A.variety)
      (schemeTorusPoints K Ω Unit y.2.toMul) =
    Limits.prod.lift y.1.toMul (schemeTorusPoints K Ω Unit y.2.toMul) ≫
      Limits.prod.lift (1 : productScheme A Unit ⟶ A.variety) Limits.prod.snd
  apply Limits.prod.hom_ext
  · rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.lift_fst, MonObj.comp_one]
  · rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd, Limits.prod.lift_snd]

end Q484.Readout
