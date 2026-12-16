import Q484.Rank.PowerAdd
import Q484.Rank.PowerBaseObject

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory
noncomputable section

private theorem pullback_symm_mul {K : Type} [Field K] [Algebra ℚ K]
    (A : Over (Spec (.of ℚ))) [GrpObj A] (X : Over (Spec (.of K)))
    (a b : X ⟶ ambientBase A K) :
    let e := (Over.mapPullbackAdj (fieldSpecMap ℚ K)).homEquiv X A
    e.symm (a * b) = e.symm a * e.symm b := by
  let e := (Over.mapPullbackAdj (fieldSpecMap ℚ K)).homEquiv X A
  have hm (u v : (Over.map (fieldSpecMap ℚ K)).obj X ⟶ A) : e (u * v) = e u * e v := by
    simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
  apply e.injective
  rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem powerBaseMultiplicative (A : AbelianVariety ℚ) :
    powerMultiplicative A (AlgebraicClosure ℚ) (powerBaseObject A)
      (powerBaseIso A) (powerBaseIso_snd A) := by
  let K := AlgebraicClosure ℚ
  let B := (powerBaseObject A).variety
  let F := Over.map (fieldSpecMap ℚ K)
  let p := powerProjectionOver A K (powerBaseObject A) (powerBaseIso A) (powerBaseIso_snd A)
  let a := CartesianMonoidalCategory.fst B B
  let b := CartesianMonoidalCategory.snd B B
  let e := (Over.mapPullbackAdj (fieldSpecMap ℚ K)).homEquiv (B ⊗ B) A.variety
  have hp (t : B ⊗ B ⟶ B) : F.map t ≫ p = e.symm t := by
    apply Over.OverMorphism.ext
    change t.left ≫ 𝟙 _ ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K) =
      t.left ≫ pullback.fst A.variety.hom (fieldSpecMap ℚ K)
    exact congrArg (fun u => t.left ≫ u)
      (Category.id_comp (pullback.fst A.variety.hom (fieldSpecMap ℚ K)))
  change F.map (a * b) ≫ p = (F.map a ≫ p) * (F.map b ≫ p)
  rw [hp, hp, hp]
  exact pullback_symm_mul (K := K) A.variety (B ⊗ B) a b

end
end Q484.Rank
