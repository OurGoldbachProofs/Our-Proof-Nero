import Q484.Geometry.Bost
import Q484.Geometry.KernelAction
import Q484.Geometry.KernelPolynomial
import Q484.Geometry.LineSections

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K}
    (E F : VectorExtension A) (f : E.total ⟶ F.total) [IsMonHom f]
    (hf : f ≫ F.projection = E.projection)

def kernelAdditive : E.kernelCoordinates →+ F.kernelCoordinates where
  toFun v i := (Scheme.ΓSpecIso (.of K)).hom
    (E.kernelMap F f hf (fieldSource K) (fun j => (Scheme.ΓSpecIso (.of K)).inv (v j)) i)
  map_zero' := by
    funext i
    simp
    rw [show (fun _ : Fin E.degree => (0 : Γ((fieldSource K).left, ⊤))) = 0 from rfl, map_zero]
    simp
  map_add' v w := by
    funext i
    have h : (fun j => (Scheme.ΓSpecIso (.of K)).inv ((v + w) j)) =
        (fun j => (Scheme.ΓSpecIso (.of K)).inv (v j)) +
        (fun j => (Scheme.ΓSpecIso (.of K)).inv (w j)) := by
      funext j
      simp
    rw [h, map_add, Pi.add_apply, map_add]
    rfl

theorem kernelAdditive_ray (v : E.kernelCoordinates) (i : Fin F.degree) :
    ∃ P : Polynomial K, ∀ c : K, P.eval c = E.kernelAdditive F f hf (c • v) i := by
  let s := fun j => (Scheme.ΓSpecIso (.of (Polynomial K))).inv
    (Polynomial.X * Polynomial.C (v j))
  refine ⟨(Scheme.ΓSpecIso (.of (Polynomial K))).hom
    (E.kernelMap F f hf (lineSource K) s i), ?_⟩
  intro c
  rw [← linePoint_appTop_section]
  have h := congrFun (E.kernelMap_natural F f hf (linePoint c) s) i
  have hs : (fun j => (linePoint c).left.appTop (s j)) =
      (fun j => (Scheme.ΓSpecIso (.of K)).inv ((c • v) j)) := by
    funext j
    refine (linePoint_appTop_inv c (Polynomial.X * Polynomial.C (v j))).trans ?_
    apply congrArg (fun x : K => (Scheme.ΓSpecIso (.of K)).inv x)
    change Polynomial.eval c (Polynomial.X * Polynomial.C (v j)) = c * v j
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [hs] at h
  exact congrArg (fun x => (Scheme.ΓSpecIso (.of K)).hom x) h.symm

variable [CharZero K]

def kernelLinearMap : E.kernelCoordinates →ₗ[K] F.kernelCoordinates :=
  { E.kernelAdditive F f hf with
    map_smul' := kernel_polynomial _ (E.kernelAdditive_ray F f hf) }

theorem kernelLinearMap_spec (v : E.kernelCoordinates) :
    (F.kernelPoint (E.kernelLinearMap F f hf v)).toMul = (E.kernelPoint v).toMul ≫ f := by
  have h : (fun i => (Scheme.ΓSpecIso (.of K)).inv (E.kernelLinearMap F f hf v i)) =
      E.kernelMap F f hf (fieldSource K) (fun i => (Scheme.ΓSpecIso (.of K)).inv (v i)) := by
    funext i
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id _
  unfold kernelPoint
  rw [h, E.kernelMap_spec]
  rfl

end
end Q484.Geometry.VectorExtension


