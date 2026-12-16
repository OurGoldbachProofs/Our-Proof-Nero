import Q484.Curve.StollCofiniteRegular
import Q484.Curve.StollDifferentialDivisor
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem stollAffineDerivation [Algebra k C.left.functionField]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1) (δ : Derivation k F F) :
    {x : Pts | ¬ ∀ r : stollStalk C x, ∃ y : stollStalk C x,
      δ (algebraMap (stollStalk C x) F r) = algebraMap (stollStalk C x) F y}.Finite := by
  obtain ⟨_, ⟨U : C.left.Opens,hU,rfl⟩,hx,_⟩ :=
    C.left.isBasis_affineOpens.exists_subset_of_mem_open
      (show genericPoint C.left ∈ (Set.univ : Set C.left) from trivial) isOpen_univ
  letI : Nonempty U := ⟨⟨_,hx⟩⟩
  exact stollCofiniteRegular C hxC U hU δ

theorem stollAffineDifferentialDivisor [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    [∀ x : Pts, Algebra.EssFiniteType k (stollStalk C x)]
    (hxC : topologicalKrullDim C.left ≤ 1) (hk : Algebra.trdeg k F ≤ 1)
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (expand : ∀ x : Pts, stollStalk C x →ₐ[k] PowerSeries k)
    (param : ∀ x, expand x (π x) = PowerSeries.X)
    (δ : Derivation k F F) (t : F) (ht : δ t = 1) :
    ∃ (a : Pts → Fˣ) (R : Pts →₀ ℤ) (D : ∀ x : Pts, Derivation k (stollStalk C x) (stollStalk C x)),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) F (π x)))⁻¹) ∧
      (∀ x, stollPrincipal C hxC π irr (a x) x = R x) ∧
      (∀ x, D x (π x) = 1) ∧
      (∀ x r, algebraMap (stollStalk C x) F (D x r) = (a x).val * δ (algebraMap (stollStalk C x) F r)) ∧
      ∀ x r, PowerSeries.derivative (expand x r) = expand x (D x r) := by
  exact stollDifferentialDivisor C hxC hk π irr expand param δ t ht
    (stollAffineDerivation C hxC δ)

end Q484.Curve
