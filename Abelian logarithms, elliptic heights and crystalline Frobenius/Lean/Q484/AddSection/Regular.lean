import Q484.Geometry.TorsorDifference
import Q484.Geometry.AmbientKernel
import Q484.Geometry.SectionScalar

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {T : Over (Spec (.of K))} {U : Fin 3 → Over (Spec (.of K))}
    (f : ∀ i, U i ⟶ A.variety) (p : ∀ i, T ⟶ U i)
    (h : (Additive.ofMul (p 0 ≫ f 0) : schemePoints A.variety T) +
      Additive.ofMul (p 1 ≫ f 1) = Additive.ofMul (p 2 ≫ f 2))
    (s : ∀ i, U i ⟶ E.total) (hs : ∀ i, s i ≫ E.projection = f i)

include h hs in
theorem graphRegular :
    ∃! W : Fin E.degree → Γ(T.left, ⊤),
      E.kernel T W = Additive.ofMul (p 0 ≫ s 0) + Additive.ofMul (p 1 ≫ s 1) -
        Additive.ofMul (p 2 ≫ s 2) := by
  have hp (i : Fin 3) : E.project T (Additive.ofMul (p i ≫ s i)) =
      Additive.ofMul (p i ≫ f i) :=
    congrArg Additive.ofMul ((Category.assoc _ _ _).trans (congrArg (p i ≫ ·) (hs i)))
  let a : schemePoints E.total T := Additive.ofMul (p 0 ≫ s 0) + Additive.ofMul (p 1 ≫ s 1)
  have he : E.project T a = E.project T (Additive.ofMul (p 2 ≫ s 2)) := by
    unfold a
    rw [map_add, hp, hp, hp, h]
  exact E.existsUnique_torsorDifference a.toMul (p 2 ≫ s 2) (congrArg Additive.toMul he)

theorem graphRegular_eval (W : Fin E.degree → Γ(T.left, ⊤))
    (hw : E.kernel T W = Additive.ofMul (p 0 ≫ s 0) + Additive.ofMul (p 1 ≫ s 1) -
      Additive.ofMul (p 2 ≫ s 2))
    {L : Type} [Field L] [Algebra K L] (u : Over.mk (fieldSpecMap K L) ⟶ T) :
    (Additive.ofMul (u ≫ p 0 ≫ s 0) + Additive.ofMul (u ≫ p 1 ≫ s 1) -
      Additive.ofMul (u ≫ p 2 ≫ s 2) : E.ambientPoints L) =
      E.ambientKernel L (fun i => sectionScalar T L (W i) u) := by
  have he := E.natural u W
  rw [hw, map_sub, map_add] at he
  refine he.trans ?_
  exact congrArg (E.kernel (Over.mk (fieldSpecMap K L))) (funext fun i =>
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id
      (u.left.appTop (W i))).symm)

end Q484.AddSection
