import Q484.Curve.StollSectionExpansion
import Q484.Curve.StollSectionMultiply
import Q484.Curve.StollCanonicalRank

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]

theorem stollCanonicalProduct
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (K d : Pts →₀ ℤ)
    [FiniteDimensional k (stollSections C π irr d)]
    (G U : Submodule k (PowerSeries k)) (hU : U ≤ G)
    (E : G ≃ₗ[k] stollSections C π irr K)
    (mem : ∀ w : G, w.val ∈ U ↔ (E w).val ∈ stollSections C π irr (K-d))
    (o : Pts) (ho : d o = 0)
    (expand : stollStalk C o →ₐ[k] PowerSeries k) (param : expand (π o) = PowerSeries.X)
    (germ : G →ₗ[k] stollStalk C o) (origin : ∀ w : G, expand (germ w) = w.val)
    (a : Fˣ) (rel : ∀ w : G, algebraMap (stollStalk C o) F (germ w) = a.val * (E w).val) :
    ∃ W : Submodule k (PowerSeries k), FiniteDimensional k W ∧
      (∀ u ∈ U, ∀ f ∈ W, u*f ∈ G) ∧ finrank k W = finrank k (stollSections C π irr d) := by
  obtain ⟨g,hg,_,inj⟩ := stollSectionExpansion C π irr d o ho expand param
  refine ⟨LinearMap.range (expand.toLinearMap.comp g),inferInstance,?_,
    (LinearEquiv.ofInjective _ inj).finrank_eq.symm⟩
  rintro u hu _ ⟨f,rfl⟩
  let w : G := ⟨u,hU hu⟩
  let z : stollSections C π irr K :=
    ⟨(E w).val * f.val,stollSections_mul_sub C π irr K d ((mem w).mp hu) f.property⟩
  have h : germ (E.symm z) = germ w * g f := by
    apply IsFractionRing.injective (stollStalk C o) F
    rw [map_mul,rel,rel,hg,E.apply_symm_apply,mul_assoc]
  have e := origin (E.symm z)
  rw [h,map_mul,origin] at e
  exact (show u * (expand.toLinearMap.comp g) f = (E.symm z).val from e).symm ▸
    (E.symm z).property

end Q484.Curve
