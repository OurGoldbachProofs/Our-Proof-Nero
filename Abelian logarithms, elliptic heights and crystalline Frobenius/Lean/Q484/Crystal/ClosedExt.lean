import Mathlib

namespace Q484.Crystal

open AlgebraicGeometry CategoryTheory

universe u

/-- On a reduced Jacobson overlap, equality of residual points suffices
for equality of two maps into a separated relative target. -/
theorem closed_residue_ext {X Y S : Scheme.{u}} [IsReduced X] [JacobsonSpace ↥X]
    (f g : X ⟶ Y) (i : Y ⟶ S) [IsSeparated i]
    (hbase : f ≫ i = g ≫ i)
    (h : ∀ x : X, IsClosed {x} →
      X.fromSpecResidueField x ≫ f = X.fromSpecResidueField x ≫ g) : f = g := by
  refine ext_of_fromSpecResidueField_eq f g i (Set.univ ∩ closedPoints X) ?_
    (fun x hx => h x hx.2) hbase
  rw [dense_iff_closure_eq,
    JacobsonSpace.closure_inter_closedPoints_eq_closure isOpen_univ.isLocallyClosed,
    closure_univ]

/-- On a finite type overlap over an algebraically closed field the
underlying closed points themselves already determine the maps. -/
theorem closed_point_ext {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [IsReduced X] (f g : X ⟶ Y)
    (i : Y ⟶ Spec (.of k)) [IsSeparated i] [LocallyOfFiniteType i]
    [LocallyOfFiniteType (f ≫ i)] (hbase : f ≫ i = g ≫ i)
    (h : ∀ x : X, IsClosed {x} → f x = g x) : f = g :=
  ext_of_apply_eq i Set.univ isOpen_univ.isLocallyClosed dense_univ
    (fun x _ hx => h x hx) hbase

end Q484.Crystal
