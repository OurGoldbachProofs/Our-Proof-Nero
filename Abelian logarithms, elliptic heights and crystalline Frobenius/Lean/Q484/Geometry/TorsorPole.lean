import Q484.Geometry.AmbientKernel
import Q484.Geometry.TorsorDifference
import Q484.Geometry.SectionScalar

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {T U : Over (Spec (.of K))} (j : U ⟶ T) (s : U ⟶ E.total) (b : T ⟶ E.total)
    (hs : s ≫ E.projection = (j ≫ b) ≫ E.projection)
    (L : Type) [Field L] [Algebra K L]

include hs in
theorem torsorPole_eval (h : Γ(T.left, ⊤)) (d : ℕ) (q : Fin E.degree → Γ(T.left, ⊤))
    (hq : ∀ i, j.left.appTop (q i) = (j.left.appTop h) ^ d *
      E.torsorDifference s (j ≫ b) hs i)
    (x : Over.mk (fieldSpecMap K L) ⟶ U) (hx : sectionScalar T L h (x ≫ j) ≠ 0) :
    (Additive.ofMul (x ≫ s) : E.ambientPoints L) = Additive.ofMul ((x ≫ j) ≫ b) +
      E.ambientKernel L ((sectionScalar T L h (x ≫ j) ^ d)⁻¹ •
        (fun i => sectionScalar T L (q i) (x ≫ j))) := by
  have hv : (sectionScalar T L h (x ≫ j) ^ d)⁻¹ •
        (fun i => sectionScalar T L (q i) (x ≫ j)) =
      fun i => sectionScalar U L (E.torsorDifference s (j ≫ b) hs i) x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    have hn := pow_ne_zero d hx
    rw [← sectionScalar_pull L j h x] at hn
    rw [← sectionScalar_pull, ← sectionScalar_pull, hq]
    simp only [sectionScalar, map_mul, map_pow] at hn ⊢
    exact inv_mul_cancel_left₀ hn _
  rw [hv, Category.assoc, add_comm, ← sub_eq_iff_eq_add]
  refine (E.torsorDifference_spec (x ≫ s) (x ≫ j ≫ b)
    (by rw [Category.assoc, Category.assoc, hs])).symm.trans ?_
  rw [E.torsorDifference_natural s (j ≫ b) hs x]
  exact congrArg (E.kernel (Over.mk (fieldSpecMap K L))) (funext fun i =>
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id
      (x.left.appTop (E.torsorDifference s (j ≫ b) hs i))).symm)

end Q484.Geometry.VectorExtension


