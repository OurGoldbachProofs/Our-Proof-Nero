import Q484.Geometry.AffineEval
import Q484.Geometry.BasePoints

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
namespace Q484.Geometry
noncomputable section
attribute [local instance] sectionAlgebra
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : Over (Spec (.of K))} (U : A.left.Opens) (hU : IsAffineOpen U)

def baseChart (hU : IsAffineOpen U) :
    Spec (.of (Γ(A.left, U) ⊗[K] L)) ⟶ (ambientBase A L).left := by
  let i : Γ(A.left, U) →ₐ[K] (Γ(A.left, U) ⊗[K] L) := Algebra.TensorProduct.includeLeft
  let j : L →ₐ[K] (Γ(A.left, U) ⊗[K] L) := Algebra.TensorProduct.includeRight
  refine pullback.lift (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ hU.fromSpec)
    (Spec.map (CommRingCat.ofHom j.toRingHom)) ?_
  rw [Category.assoc, sectionAlgebra_fromSpec (A := A) U hU, fieldSpecMap,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact (i.commutes a).trans (j.commutes a).symm

set_option backward.isDefEq.respectTransparency false in
theorem baseChart_points (x : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (ambientEval U x hx)
      (AlgHom.id K L) (fun _ _ => Commute.all _ _)).toRingHom) ≫
      baseChart (A := A) (L := L) U hU = (ambientBasePoint x).left := by
  let ev := Algebra.TensorProduct.lift (ambientEval U x hx)
    (AlgHom.id K L) (fun _ _ => Commute.all _ _)
  let i : Γ(A.left, U) →ₐ[K] (Γ(A.left, U) ⊗[K] L) := Algebra.TensorProduct.includeLeft
  let j : L →ₐ[K] (Γ(A.left, U) ⊗[K] L) := Algebra.TensorProduct.includeRight
  apply pullback.hom_ext (f := A.hom) (g := fieldSpecMap K L)
  · rw [Category.assoc, ambientBasePoint_fst, baseChart, pullback.lift_fst]
    have hi : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
        CommRingCat.ofHom (ambientEval U x hx).toRingHom := by
      ext a
      change ev (i a) = ambientEval U x hx a
      simp [ev, i]
    rw [← Spec.map_comp_assoc, hi, ambientEval_fromSpec U x hx hU]
  · rw [Category.assoc, ambientBasePoint_snd, baseChart, pullback.lift_snd]
    have hj : CommRingCat.ofHom j.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
        𝟙 (CommRingCat.of L) := by
      ext a
      change ev (j a) = a
      simp [ev, j]
    rw [← Spec.map_comp, hj, Spec.map_id]
    rfl

end
end Q484.Geometry
