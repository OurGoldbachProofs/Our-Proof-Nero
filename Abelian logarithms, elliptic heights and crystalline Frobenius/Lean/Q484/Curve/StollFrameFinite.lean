import Q484.Curve.StollPrincipal
import Q484.Curve.DVROrders

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type} [Field k] [IsAlgClosed k] (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem stoll_frame_finite (hxC : topologicalKrullDim C.left ≤ 1)
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (G : Submodule k (PowerSeries k))
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x)
    (o : Pts) (faithful : Function.Injective (germ o))
    (frame : Pts → Fˣ) (finite : (Set.range frame).Finite)
    (relation : ∀ x w, algebraMap (stollStalk C x) F (germ x w) =
      (frame x).val * algebraMap (stollStalk C o) F (germ o w)) :
    (∀ x, Function.Injective (germ x)) ∧
    ∀ w : G, w ≠ 0 → {x | π x ∣ germ x w}.Finite := by
  have separate (x : Pts) : Function.Injective (germ x) := by
    intro a b e
    apply faithful
    apply IsFractionRing.injective (stollStalk C o) F
    apply mul_left_cancel₀ (frame x).ne_zero
    rw [← relation,← relation,e]
  refine ⟨separate,?_⟩
  intro w hw
  have h : algebraMap (stollStalk C o) F (germ o w) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (stollStalk C o) F)]
    exact (map_ne_zero_iff _ faithful).mpr hw
  let r : Fˣ := Units.mk0 _ h
  have bad := finite.biUnion (fun u _ => stoll_regular_cofinite C hxC ((u*r)⁻¹).val)
  apply bad.subset
  intro x hx
  refine Set.mem_biUnion ⟨x,rfl⟩ ?_
  rintro ⟨y,hy⟩
  have unit : germ x w * y = 1 := by
    apply IsFractionRing.injective (stollStalk C x) F
    rw [map_mul,map_one,relation,hy]
    exact (frame x * r).val_inv
  apply (irr x).not_isUnit
  exact isUnit_of_dvd_one (unit ▸ dvd_mul_of_dvd_left hx y)

end Q484.Curve

