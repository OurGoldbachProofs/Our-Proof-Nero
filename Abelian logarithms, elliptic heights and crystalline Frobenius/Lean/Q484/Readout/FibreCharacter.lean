import Q484.Readout.FibreLinear
import Q484.Geometry.AmbientKernel
import Q484.Geometry.TorsorDifference

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.PositiveSection Matrix MvPolynomial

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)

theorem fibreDifference (a b : Over.mk (fieldSpecMap K ℂ) ⟶ E.total)
    (hab : a ≫ E.projection = b ≫ E.projection) :
    Additive.ofMul a = Additive.ofMul b + E.ambientKernel ℂ
      (fun i => (Scheme.ΓSpecIso (.of ℂ)).hom (E.torsorDifference a b hab i)) := by
  have h : (fun i => (Scheme.ΓSpecIso (.of ℂ)).inv
      ((Scheme.ΓSpecIso (.of ℂ)).hom (E.torsorDifference a b hab i))) =
      E.torsorDifference a b hab := by
    funext i
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id _
  change Additive.ofMul a = Additive.ofMul b + E.kernel _
    (fun i => (Scheme.ΓSpecIso (.of ℂ)).inv
      ((Scheme.ΓSpecIso (.of ℂ)).hom (E.torsorDifference a b hab i)))
  rw [h, E.torsorDifference_spec, add_comm, sub_add_cancel]

theorem fibreCharacter {J σ V : Type} [Fintype J] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (exp : V →+ E.ambientPoints ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (H : J → (Fin n → ℂ) →ₗ[ℂ] ℂ) (m : J → Fin n → ℤ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (hu : ∀ w, exp (e (u w)) = E.ambientKernel ℂ w)
    (index : J → Fin E.degree → σ) (z : σ → ℂ)
    (a b : J → (Over.mk (fieldSpecMap K ℂ) ⟶ E.total))
    (hab : ∀ j, a j ≫ E.projection = b j ≫ E.projection)
    (hz : ∀ j i, z (index j i) =
      (Scheme.ΓSpecIso (.of ℂ)).hom (E.torsorDifference (a j) (b j) (hab j) i)) :
    let T := (e.trans t).toLinearMap.comp u
    (∏ j, character e exp (m j) (Additive.ofMul (b j))) *
      Complex.exp (eval z (fibreLinear index (fun j => (H j).comp T))) =
      ∏ j, character e exp (m j) (Additive.ofMul (a j)) := by
  intro T
  choose v hv using fun j => onto (Additive.ofMul (b j))
  have hbase (j : J) : exp (t.symm (t (v j))) = Additive.ofMul (b j) := by
    rw [t.symm_apply_apply, hv]
  have hy (j : J) : Additive.ofMul (a j) =
      exp (t.symm (t (v j))) + exp (t.symm (T (fun i => z (index j i)))) := by
    rw [hbase]
    change _ = _ + exp (t.symm (t (e (u (fun i => z (index j i))))))
    rw [t.symm_apply_apply, hu, funext (hz j)]
    exact fibreDifference E _ _ (hab j)
  simpa only [hbase] using fibreLinear_product e exp ker t H m hp index T z
    (fun j => t (v j)) (fun j => Additive.ofMul (a j)) hy

end Q484.Readout

