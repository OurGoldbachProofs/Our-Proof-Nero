import Q484.Geometry.UniversalKernel
import Q484.Geometry.SmallChart

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section

def kernelEvalPoint (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    {n : ℕ} (v : Fin n → L) : Over.mk (fieldSpecMap K L) ⟶ kernelTest K n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) v).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) v).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin n) K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext k
    exact (MvPolynomial.aeval (R := K) v).commutes k)

namespace VectorExtension
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (L : Type) [Field L] [Algebra K L]

def ambientKernel : (Fin E.degree → L) →+ E.ambientPoints L :=
  (E.kernel (Over.mk (fieldSpecMap K L))).comp
    { toFun := fun v i => (Scheme.ΓSpecIso (.of L)).inv (v i)
      map_zero' := funext fun _ => map_zero (Scheme.ΓSpecIso (.of L)).inv.hom
      map_add' := fun v w => funext fun i =>
        map_add (Scheme.ΓSpecIso (.of L)).inv.hom (v i) (w i) }

theorem project_ker_le_ambientKernel :
    (E.project (Over.mk (fieldSpecMap K L))).ker ≤ (E.ambientKernel L).range := by
  rw [E.project_kernel]
  rintro _ ⟨v, rfl⟩
  refine ⟨fun i => (Scheme.ΓSpecIso (.of L)).hom (v i), ?_⟩
  exact congrArg (E.kernel (Over.mk (fieldSpecMap K L)))
    (funext fun i => ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id (v i))

theorem ambientKernel_apply (v : Fin E.degree → L) :
    (E.ambientKernel L v).toMul =
      kernelEvalPoint K v ≫ (E.kernel (kernelTest K E.degree) (kernelVars K E.degree)).toMul := by
  have h (i : Fin E.degree) : (kernelEvalPoint K v).left.appTop (kernelVars K E.degree i) =
      (Scheme.ΓSpecIso (.of L)).inv (v i) := by
    have he : (kernelEvalPoint K v).left.appTop (kernelVars K E.degree i) =
        (Scheme.ΓSpecIso (.of L)).inv (MvPolynomial.aeval (R := K) v (MvPolynomial.X i)) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (MvPolynomial.aeval (R := K) v).toRingHom)).symm (MvPolynomial.X i)
    simpa only [MvPolynomial.aeval_X] using he
  have hn := E.natural (kernelEvalPoint K v) (kernelVars K E.degree)
  rw [funext h] at hn
  exact congrArg Additive.toMul hn.symm

theorem ambientKernel_left (v : Fin E.degree → L) :
    (E.ambientKernel L v).toMul.left =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) v).toRingHom) ≫
        (E.kernel (kernelTest K E.degree) (kernelVars K E.degree)).toMul.left := by
  rw [E.ambientKernel_apply]
  rfl

end VectorExtension
end
end Q484.Geometry
