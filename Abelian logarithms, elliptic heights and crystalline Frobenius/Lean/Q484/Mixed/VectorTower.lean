import Q484.Mixed.VectorPoints
import Q484.Readout.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry Q484.Readout
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (T F L : Type) [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L]

def vectorTower : vectorPoints E T F →+ vectorPoints E T L where
  toFun x := (towerPoints K F L E.total x.1, Additive.ofMul
    (fun i => Units.map (algebraMap F L).toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact map_zero (towerPoints K F L E.total)
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map (algebraMap F L).toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact map_add (towerPoints K F L E.total) x.1 y.1
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map (algebraMap F L).toMonoidHom) _ _

theorem vectorTower_injective : Function.Injective (vectorTower E T F L) := by
  intro x y h
  apply Prod.ext
  · exact towerPoints_injective K F L E.total (congrArg Prod.fst h)
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    apply (algebraMap F L).injective
    exact congrArg (fun z : vectorPoints E T L => ((z.2.toMul i : Lˣ) : L)) h

theorem vectorTower_marked (R : E.points × Additive (T → Kˣ)) :
    vectorTower E T F L (vectorMarked E T R) = vectorMarked E T R := by
  apply Prod.ext
  · have h : towerArrow K F L ≫ fieldPointArrow K F = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K F L)
    change Additive.ofMul (towerArrow K F L ≫ fieldPointArrow K F ≫ R.1.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ R.1.toMul)
    rw [← Category.assoc, h]
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    exact (IsScalarTower.algebraMap_apply K F L (R.2.toMul i : K)).symm

theorem vectorTower_act [Normal K F] (σ : L ≃ₐ[K] L) (x : vectorPoints E T F) :
    vectorTower E T F L (vectorAct E T (σ.restrictNormal F) x) =
      vectorAct E T σ (vectorTower E T F L x) := by
  apply Prod.ext
  · exact towerPoints_commutes K F L E.total σ x.1
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    exact σ.restrictNormal_commutes F (x.2.toMul i : F)

end
end Q484.Mixed
