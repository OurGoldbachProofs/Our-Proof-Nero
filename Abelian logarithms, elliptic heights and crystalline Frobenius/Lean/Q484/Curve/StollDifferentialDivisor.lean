import Q484.Curve.StollParameterRegular
import Q484.Curve.StollResidueParameter
import Q484.Curve.StollPrincipal
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem stollDifferentialDivisor [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    [∀ x : Pts, Algebra.EssFiniteType k (stollStalk C x)]
    (hxC : topologicalKrullDim C.left ≤ 1) (hk : Algebra.trdeg k F ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k)
    (param : ∀ x, expand x (π x) = PowerSeries.X)
    (δ : Derivation k F F) (t : F) (ht : δ t = 1)
    (regular : {x : Pts | ¬ ∀ r : stollStalk C x, ∃ y : stollStalk C x,
      δ (algebraMap (stollStalk C x) F r) = algebraMap (stollStalk C x) F y}.Finite) :
    ∃ (a : Pts → Fˣ) (R : Pts →₀ ℤ) (D : ∀ x : Pts, Derivation k (stollStalk C x) (stollStalk C x)),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) F (π x)))⁻¹) ∧
      (∀ x, stollPrincipal C hxC π irr (a x) x = R x) ∧
      (∀ x, D x (π x) = 1) ∧
      (∀ x r, algebraMap (stollStalk C x) F (D x r) = (a x).val * δ (algebraMap (stollStalk C x) F r)) ∧
      ∀ x r, PowerSeries.derivative (expand x r) = expand x (D x r) := by
  classical
  have nz (x : Pts) := stollIrreducibleDerivative hk δ t ht (π x) (irr x)
  let a : Pts → Fˣ := fun x => Units.mk0 _ (inv_ne_zero (nz x))
  choose D hd eq der using fun x => stollParameterRegular hk δ t ht (π x) (irr x)
    (stollResidueParameter C x (π x) (irr x)) (expand x) (param x)
  have fin : (Function.support fun x : Pts => stollPrincipal C hxC π irr (a x) x).Finite := by
    apply (regular.union (stoll_regular_cofinite C hxC t)).subset
    intro x hx
    by_contra h
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at h
    obtain ⟨hr,r,hr'⟩ := h
    obtain ⟨y,hy⟩ := hr (π x)
    have e := eq x r
    rw [hr',ht,mul_one] at e
    have unit : D x r * y = 1 := by
      apply IsFractionRing.injective (stollStalk C x) F
      rw [map_mul,e,← hy,inv_mul_cancel₀ (nz x),map_one]
    let u : (stollStalk C x)ˣ := ⟨D x r,y,unit,(mul_comm _ _).trans unit⟩
    apply hx
    exact (stollPrincipal_normalized C hxC π irr x u 0 (a x)
      (by rw [pow_zero,mul_one]; exact e.symm)).trans (Nat.cast_zero)
  exact ⟨a,Finsupp.ofSupportFinite _ fin,D,fun _ => rfl,fun _ => rfl,hd,eq,der⟩

end Q484.Curve
