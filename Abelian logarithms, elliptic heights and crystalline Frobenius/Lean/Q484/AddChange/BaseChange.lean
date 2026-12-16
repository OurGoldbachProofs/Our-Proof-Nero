import Q484.Geometry.SmallChart
import Q484.Geometry.AffineEval
import Q484.Geometry.FieldTopology

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
noncomputable section
attribute [local instance] sectionAlgebra

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

def changeArrow (σ : F →ₐ[K] L) :
    Over.mk (fieldSpecMap K L) ⟶ Over.mk (fieldSpecMap K F) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K F)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext k
    exact σ.commutes k)

variable {T : Over (Spec (.of K))}

theorem change_mem (σ : F →ₐ[K] L) (V : T.left.Opens)
    (y : Over.mk (fieldSpecMap K F) ⟶ T) :
    (changeArrow σ ≫ y).left (⊥ : PrimeSpectrum L) ∈ V ↔
      y.left (⊥ : PrimeSpectrum F) ∈ V := by
  have h : (changeArrow σ).left (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum F) :=
    Subsingleton.elim (α := PrimeSpectrum F) _ _
  change y.left ((changeArrow σ).left (⊥ : PrimeSpectrum L)) ∈ V ↔ _
  rw [h]

theorem change_eval (σ : F →ₐ[K] L) (V : T.left.Opens)
    (y : Over.mk (fieldSpecMap K F) ⟶ T)
    (hb : y.left (⊥ : PrimeSpectrum F) ∈ V)
    (hb' : (changeArrow σ ≫ y).left (⊥ : PrimeSpectrum L) ∈ V)
    (f : Γ(T.left, V)) :
    σ (ambientEval V y hb f) = ambientEval V (changeArrow σ ≫ y) hb' f := by
  letI : Algebra F L := σ.toRingHom.toAlgebra
  exact (sectionValue_fieldSpecMap (K := F) (L := L) V f y.left hb' hb).symm

variable {A : AbelianVariety K}

abbrev changePoint (E : VectorExtension A) (σ : F →ₐ[K] L) (Y : E.ambientPoints F) :
    E.ambientPoints L := restrictPoints E.total (changeArrow σ) Y

theorem change_relation (E : VectorExtension A) (σ : F →ₐ[K] L)
    (Y : E.ambientPoints F) (R : E.points) (n j : ℕ)
    (h : n • Y = j • restrictPoints E.total (fieldPointArrow K F) R) :
    n • changePoint E σ Y = j • restrictPoints E.total (fieldPointArrow K L) R := by
  have hc : changeArrow σ ≫ fieldPointArrow K F = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (changeArrow σ)
  have hr : restrictPoints E.total (changeArrow σ)
      (restrictPoints E.total (fieldPointArrow K F) R) =
      restrictPoints E.total (fieldPointArrow K L) R := by
    apply Additive.toMul.injective
    change changeArrow σ ≫ fieldPointArrow K F ≫ R.toMul =
      fieldPointArrow K L ≫ R.toMul
    rw [← Category.assoc, hc]
  unfold changePoint
  rw [← map_nsmul, h, map_nsmul, hr]

end
end Q484.AddChange
