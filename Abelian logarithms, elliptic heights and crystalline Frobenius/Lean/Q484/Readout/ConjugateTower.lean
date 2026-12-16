import Q484.Readout.SchemeGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry
noncomputable section

/-- Restriction of points along a specified embedding, without choosing
an algebra structure of the intermediate field on the complex numbers. -/
def embeddingArrow {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    (σ : L →ₐ[K] ℂ) : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk (fieldSpecMap K L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K ℂ))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact σ.commutes x)

variable (K L Ω : Type) [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

def conjugateEmbedding (g : L ≃ₐ[K] L) : L →ₐ[K] ℂ :=
  (IsScalarTower.toAlgHom K Ω ℂ).comp ((IsScalarTower.toAlgHom K L Ω).comp g.toAlgHom)

theorem conjugateEmbedding_apply (g : L ≃ₐ[K] L) (a : L) :
    conjugateEmbedding K L Ω g a = algebraMap Ω ℂ (algebraMap L Ω (g a)) := rfl

theorem conjugateTower_arrow (g : L ≃ₐ[K] L) :
    towerArrow K Ω ℂ ≫ towerArrow K L Ω ≫ galoisArrow g =
      embeddingArrow (conjugateEmbedding K L Ω g) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap Ω ℂ)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
    Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) =
      Spec.map (CommRingCat.ofHom (conjugateEmbedding K L Ω g).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  rfl

theorem conjugateTower (B : Over (Spec (.of K))) [GrpObj B] (g : L ≃ₐ[K] L)
    (x : fieldRows B L) :
    towerPoints K Ω ℂ B (towerPoints K L Ω B (g • x)) =
      restrictPoints B (embeddingArrow (conjugateEmbedding K L Ω g)) x := by
  change Additive.ofMul (towerArrow K Ω ℂ ≫ towerArrow K L Ω ≫ galoisArrow g ≫ x.toMul) =
    Additive.ofMul (embeddingArrow (conjugateEmbedding K L Ω g) ≫ x.toMul)
  rw [← conjugateTower_arrow, Category.assoc, Category.assoc]

end
end Q484.Readout
