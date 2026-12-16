import Q484.Geometry.Galois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

noncomputable section
universe u

variable (K L Ω : Type u) [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

def towerArrow : Over.mk (fieldSpecMap K Ω) ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk (fieldSpecMap L Ω) (by
    change Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply K L Ω x).symm)

variable (E : Over (Spec (.of K))) [GrpObj E]

abbrev towerPoints := restrictPoints E (towerArrow K L Ω)

theorem towerPoints_injective : Function.Injective (towerPoints K L Ω E) := by
  have : Epi (towerArrow K L Ω).left := fieldSpecMap_epi L Ω
  exact restrictPoints_injective E _

variable [Normal K L]

theorem towerArrow_commutes (σ : Ω ≃ₐ[K] Ω) :
    towerArrow K L Ω ≫ galoisArrow (σ.restrictNormal L) =
      galoisArrow σ ≫ towerArrow K L Ω := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
    Spec.map (CommRingCat.ofHom (σ.restrictNormal L).toRingEquiv.toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap L Ω))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact σ.restrictNormal_commutes L x

theorem towerPoints_commutes (σ : Ω ≃ₐ[K] Ω) (x : schemePoints E (Over.mk (fieldSpecMap K L))) :
    towerPoints K L Ω E (σ.restrictNormal L • x) = σ • towerPoints K L Ω E x := by
  change Additive.ofMul (towerArrow K L Ω ≫ galoisArrow (σ.restrictNormal L) ≫ x.toMul) =
    Additive.ofMul (galoisArrow σ ≫ towerArrow K L Ω ≫ x.toMul)
  rw [← Category.assoc, towerArrow_commutes, Category.assoc]

end
end Q484.Readout
