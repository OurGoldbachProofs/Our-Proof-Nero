import Q484.Curve.StollFrameFinite
import Q484.Curve.StollProductFormula
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]

theorem stollOrdinary [Infinite Pts] (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (K : Pts →₀ ℤ)
    (G : Type*) [AddCommGroup G] [Module k G] (E : G ≃ₗ[k] stollSections C π irr K)
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k)
    (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x : Pts, G →ₗ[k] stollStalk C x)
    (jet : Pts → G →ₗ[k] PowerSeries k) (compat : ∀ x w, jet x w = expand x (germ x w))
    (a : Pts → Fˣ) (finite : (Set.range a).Finite) (relation : ∀ x w,
      algebraMap (stollStalk C x) F (germ x w) = (a x).val * (E w).val)
    (w : G) (hw : w ≠ 0) :
    ∃ o : Pts, Function.Injective (jet o) ∧ PowerSeries.coeff 0 (jet o w) ≠ 0 := by
  classical

  have inj (x : Pts) : Function.Injective (germ x) := by
    intro u v h
    apply E.injective
    apply Subtype.ext
    apply mul_left_cancel₀ (a x).ne_zero
    rw [← relation,← relation,h]
  have h : (E w).val ≠ 0 := by
    intro he
    exact hw (E.injective ((Subtype.ext he : E w = 0).trans (map_zero E).symm))
  let r : Fˣ := Units.mk0 _ h
  have bad := finite.biUnion (fun u _ => stoll_regular_cofinite C hxC ((u*r)⁻¹).val)
  have hz : {x | π x ∣ germ x w}.Finite := by
    apply bad.subset
    intro x hx
    refine Set.mem_biUnion ⟨x,rfl⟩ ?_
    rintro ⟨y,hy⟩
    have unit : germ x w * y = 1 := by
      apply IsFractionRing.injective (stollStalk C x) F
      rw [map_mul,map_one,relation,hy]
      exact (a x * r).val_inv
    apply (irr x).not_isUnit
    exact isUnit_of_dvd_one (unit ▸ dvd_mul_of_dvd_left hx y)
  obtain ⟨o,ho⟩ := Infinite.exists_notMem_finset hz.toFinset
  refine ⟨o,?_,?_⟩
  · intro u v h
    apply inj o
    apply dvr_expansion_injective (irr o) (expand o) (param o)
    rwa [← compat,← compat]
  · intro h
    apply ho
    apply hz.mem_toFinset.mpr
    change π o ∣ germ o w
    rw [← pow_one (π o), dvr_vanishing_iff (irr o) (expand o) (param o)]
    intro i hi
    have : i = 0 := by omega
    rwa [this,← compat]

end Q484.Curve


