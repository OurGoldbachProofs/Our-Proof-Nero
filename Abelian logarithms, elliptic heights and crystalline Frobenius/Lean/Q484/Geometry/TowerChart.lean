import Q484.Geometry.BaseChart

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace Q484.Geometry

attribute [local instance] sectionAlgebra

variable {F K L : Type} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  {A : Over (Spec (.of F))}

theorem towerChart_square (x : Over.mk (fieldSpecMap F L) ⟶ A) :
    x.left ≫ A.hom = fieldSpecMap K L ≫ fieldSpecMap F K := by
  rw [Over.w x]
  change fieldSpecMap F L = _
  rw [fieldSpecMap, fieldSpecMap, fieldSpecMap, ← Spec.map_comp]
  congr 1
  ext a
  exact IsScalarTower.algebraMap_apply F K L a

set_option backward.isDefEq.respectTransparency false in
theorem towerChart_points (U : A.left.Opens) (hU : IsAffineOpen U)
    (x : Over.mk (fieldSpecMap F L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (ambientEval U x hx)
      (IsScalarTower.toAlgHom F K L) (fun _ _ => Commute.all _ _)).toRingHom) ≫
      baseChart (A := A) (L := K) U hU =
      pullback.lift x.left (fieldSpecMap K L) (towerChart_square (K := K) x) := by
  let ev := Algebra.TensorProduct.lift (ambientEval U x hx)
    (IsScalarTower.toAlgHom F K L) (fun _ _ => Commute.all _ _)
  let i : Γ(A.left, U) →ₐ[F] (Γ(A.left, U) ⊗[F] K) := Algebra.TensorProduct.includeLeft
  let j : K →ₐ[F] (Γ(A.left, U) ⊗[F] K) := Algebra.TensorProduct.includeRight
  apply pullback.hom_ext (f := A.hom) (g := fieldSpecMap F K)
  · rw [Category.assoc, pullback.lift_fst, baseChart, pullback.lift_fst]
    have hi : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
        CommRingCat.ofHom (ambientEval U x hx).toRingHom := by
      ext a
      change ev (i a) = ambientEval U x hx a
      simp [ev, i]
    rw [← Spec.map_comp_assoc, hi, ambientEval_fromSpec U x hx hU]
  · rw [Category.assoc, pullback.lift_snd, baseChart, pullback.lift_snd]
    have hj : CommRingCat.ofHom j.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
        CommRingCat.ofHom (algebraMap K L) := by
      ext a
      change ev (j a) = algebraMap K L a
      simp [ev, j]
    rw [← Spec.map_comp, hj]

end Q484.Geometry
