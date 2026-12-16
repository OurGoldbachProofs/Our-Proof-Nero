import Q484.Mixed.Points
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed
open Q484.Geometry
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  (T : Type) {L : Type} [Field L] [Algebra K L]

abbrev vectorPoints (F : Type) [Field F] [Algebra K F] :=
  schemePoints E.total (Over.mk (fieldSpecMap K F)) × Additive (T → Fˣ)

def vectorProject : vectorPoints E T L →+ productPoints A T L where
  toFun x := (E.project _ x.1, x.2)
  map_zero' := Prod.ext (map_zero (E.project _)) rfl
  map_add' x y := Prod.ext (map_add (E.project _) x.1 y.1) rfl

def vectorAct (σ : L ≃ₐ[K] L) : vectorPoints E T L →+ vectorPoints E T L where
  toFun x := (σ • x.1, Additive.ofMul
    (fun i => Units.map σ.toRingEquiv.toRingHom.toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact smul_zero σ
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map σ.toRingEquiv.toRingHom.toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact smul_add σ _ _
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map σ.toRingEquiv.toRingHom.toMonoidHom) _ _

theorem vectorProject_act (σ : L ≃ₐ[K] L) (x : vectorPoints E T L) :
    vectorProject E T (vectorAct E T σ x) = act A T σ (vectorProject E T x) := by
  apply Prod.ext
  · exact congrArg Additive.ofMul (Category.assoc (galoisArrow σ) x.1.toMul E.projection)
  · rfl

def vectorMarked : (E.points × Additive (T → Kˣ)) →+ vectorPoints E T L where
  toFun x := (restrictPoints E.total (fieldPointArrow K L) x.1, Additive.ofMul
    (fun i => Units.map (algebraMap K L).toMonoidHom (x.2.toMul i)))
  map_zero' := by
    apply Prod.ext
    · exact map_zero _
    · apply Additive.toMul.injective
      funext i
      exact map_one (Units.map (algebraMap K L).toMonoidHom)
  map_add' x y := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply Additive.toMul.injective
      funext i
      exact map_mul (Units.map (algebraMap K L).toMonoidHom) _ _

theorem vectorAct_marked (σ : L ≃ₐ[K] L) (R : E.points × Additive (T → Kˣ)) :
    vectorAct E T σ (vectorMarked E T R) = vectorMarked E T R := by
  apply Prod.ext
  · exact smul_extendPoints σ R.1
  · apply Additive.toMul.injective
    funext i
    apply Units.ext
    exact σ.commutes _

theorem vectorProject_marked (R : E.points × Additive (T → Kˣ)) :
    vectorProject E T (vectorMarked (L := L) E T R) =
      extendMarked A T (E.project (fieldSource K) R.1, R.2) := by
  apply Prod.ext
  · exact congrArg Additive.ofMul (Category.assoc (fieldPointArrow K L) R.1.toMul E.projection)
  · rfl

end
end Q484.Mixed
