import Q484.Geometry.AffineEval
import Q484.Local.DualNaturality

open CategoryTheory AlgebraicGeometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section
attribute [local instance] sectionAlgebra

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : Over (Spec (.of K))} [GrpObj A] (U V : A.left.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)

set_option maxHeartbeats 1000000

def ambientTensorEval (x z : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) (hz : z.left (⊥ : PrimeSpectrum L) ∈ V) :
    (Γ(A.left, U) ⊗[K] Γ(A.left, V)) →ₐ[K] L :=
  Algebra.TensorProduct.lift (ambientEval U x hx) (ambientEval V z hz)
    (fun _ _ => Commute.all _ _)

def ambientAddOver :
    Over.mk (chartBase K (Γ(A.left, U) ⊗[K] Γ(A.left, V))) ⟶ A :=
  (chartPull (Algebra.TensorProduct.includeLeft :
    Γ(A.left, U) →ₐ[K] (Γ(A.left, U) ⊗[K] Γ(A.left, V))) ≫
      Over.homMk hU.fromSpec (sectionAlgebra_fromSpec (A := A) U hU)) *
  (chartPull (Algebra.TensorProduct.includeRight :
    Γ(A.left, V) →ₐ[K] (Γ(A.left, U) ⊗[K] Γ(A.left, V))) ≫
      Over.homMk hV.fromSpec (sectionAlgebra_fromSpec (A := A) V hV))

def ambientAdd : Spec (.of (Γ(A.left, U) ⊗[K] Γ(A.left, V))) ⟶ A.left :=
  (ambientAddOver (A := A) U V hU hV).left

set_option backward.isDefEq.respectTransparency false in
theorem ambientAdd_points (x z : Over.mk (fieldSpecMap K L) ⟶ A)
    (hx : x.left (⊥ : PrimeSpectrum L) ∈ U) (hz : z.left (⊥ : PrimeSpectrum L) ∈ V) :
    Spec.map (CommRingCat.ofHom (ambientTensorEval U V x z hx hz).toRingHom) ≫
      ambientAdd (A := A) U V hU hV = (x * z).left := by
  let ev := ambientTensorEval U V x z hx hz
  let t := chartPull ev
  suffices h : t ≫ ambientAddOver (A := A) U V hU hV = x * z from
    congrArg (fun u : Over.mk (fieldSpecMap K L) ⟶ A => u.left) h
  unfold ambientAddOver
  rw [MonObj.comp_mul]
  congr 1
  · apply Over.OverMorphism.ext
    let i : Γ(A.left, U) →ₐ[K] (Γ(A.left, U) ⊗[K] Γ(A.left, V)) :=
      Algebra.TensorProduct.includeLeft
    change Spec.map (CommRingCat.ofHom ev.toRingHom) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ hU.fromSpec = x.left
    have hi : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
        CommRingCat.ofHom (ambientEval U x hx).toRingHom := by
      ext a
      change ev (i a) = ambientEval U x hx a
      simp [ev, i, ambientTensorEval]
    rw [← Spec.map_comp_assoc, hi, ambientEval_fromSpec U x hx hU]
  · apply Over.OverMorphism.ext
    let j : Γ(A.left, V) →ₐ[K] (Γ(A.left, U) ⊗[K] Γ(A.left, V)) :=
      Algebra.TensorProduct.includeRight
    change Spec.map (CommRingCat.ofHom ev.toRingHom) ≫
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ hV.fromSpec = z.left
    have hj : CommRingCat.ofHom j.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
        CommRingCat.ofHom (ambientEval V z hz).toRingHom := by
      ext a
      change ev (j a) = ambientEval V z hz a
      simp [ev, j, ambientTensorEval]
    rw [← Spec.map_comp_assoc, hj, ambientEval_fromSpec V z hz hV]

end
end Q484.Geometry
