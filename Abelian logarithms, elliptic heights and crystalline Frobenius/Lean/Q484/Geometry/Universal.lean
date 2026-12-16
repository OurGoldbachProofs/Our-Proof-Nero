import Q484.Geometry.Abelian

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K]

/-- A vector extension by a separated group scheme of finite type. The kernel is specified on all test schemes,
by a natural injection from tuples of global functions. -/
structure VectorExtension (A : AbelianVariety K) where
  total : Over (Spec (.of K))
  [finiteType : LocallyOfFiniteType total.hom]
  [quasiCompact : QuasiCompact total.hom]
  [separated : IsSeparated total.hom]
  [group : GrpObj total]
  [comm : IsCommMonObj total]
  projection : total ⟶ A.variety
  [smooth : Smooth projection.left]
  [onto : Surjective projection.left]
  degree : ℕ
  kernel : ∀ T : Over (Spec (.of K)), (Fin degree → Γ(T.left, ⊤)) →+ schemePoints total T
  natural : ∀ {T U : Over (Spec (.of K))} (f : U ⟶ T) (v : Fin degree → Γ(T.left, ⊤)),
    restrictPoints total f (kernel T v) = kernel U (fun i => f.left.appTop (v i))
  faithful : ∀ T, Function.Injective (kernel T)
  additive : ∀ T (x y : schemePoints total T),
    (x + y).toMul ≫ projection =
      (Additive.ofMul (x.toMul ≫ projection) + Additive.ofMul (y.toMul ≫ projection)).toMul
  exactness : ∀ T (x : schemePoints total T),
    Additive.ofMul (x.toMul ≫ projection) = 0 ↔ x ∈ (kernel T).range

attribute [instance] VectorExtension.finiteType VectorExtension.quasiCompact
  VectorExtension.separated VectorExtension.group VectorExtension.comm
  VectorExtension.smooth VectorExtension.onto

namespace VectorExtension
variable {A : AbelianVariety K} (E : VectorExtension A)

abbrev points := schemePoints E.total (fieldSource K)

def project (T : Over (Spec (.of K))) : schemePoints E.total T →+ schemePoints A.variety T where
  toFun x := Additive.ofMul (x.toMul ≫ E.projection)
  map_add' x y := congrArg Additive.ofMul (E.additive T x y)
  map_zero' := (E.exactness T 0).mpr ((E.kernel T).range.zero_mem)

theorem project_kernel (T : Over (Spec (.of K))) :
    (E.project T).ker = (E.kernel T).range := by
  ext x
  exact E.exactness T x

/-- Initiality in the category of vector extensions over the fixed
abelian variety. In characteristic zero the induced homomorphism on
the vector kernels is linear. -/
def universal : Prop :=
  ∀ F : VectorExtension A, ∃! f : E.total ⟶ F.total,
    f ≫ F.projection = E.projection ∧
    ∀ T (x y : schemePoints E.total T),
      (x + y).toMul ≫ f =
        (Additive.ofMul (x.toMul ≫ f) + Additive.ofMul (y.toMul ≫ f)).toMul

end VectorExtension
end
end Q484.Geometry

