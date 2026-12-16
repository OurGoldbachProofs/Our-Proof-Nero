import Q484.Curve.StollChart
import Q484.Curve.SchemeParameter

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem fieldLocalization {R L : Type} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    (inj : Function.Injective (algebraMap R L)) : IsFractionRing R L where
  map_units x := IsUnit.mk0 _ ((map_ne_zero_iff _ inj).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp x.property))
  surj z := by
    obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj M z
    have hn : s.val ≠ 0 := (map_ne_zero_iff _ inj).mp (IsLocalization.map_units L s).ne_zero
    exact ⟨⟨a,⟨s.val,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩⟩,h⟩
  exists_of_eq h := ⟨1,by simpa using inj h⟩

theorem stollAffineFraction (X : Scheme.{0}) [IsIntegral X] (U : X.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    letI : Algebra Γ(X,U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
    IsFractionRing Γ(X,U) X.functionField := by
  letI : Algebra Γ(X,U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  letI : IsDomain Γ(X,U) := Function.Injective.isDomain
    (X.germToFunctionField U).hom (X.germToFunctionField_injective U)
  obtain ⟨⟨x,hx⟩⟩ := (inferInstance : Nonempty U)
  have cx : closure ({genericPoint X} : Set X) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ X).closure_genericPoint isClosed_univ
  have gx : genericPoint X ⤳ x := specializes_iff_mem_closure.mpr (by rw [cx]; trivial)
  let z : U := ⟨genericPoint X,gx.mem_open U.isOpen hx⟩
  let M := (hU.primeIdealOf z).asIdeal.primeCompl
  letI : IsLocalization M X.functionField := hU.isLocalization_stalk z
  exact fieldLocalization M (X.germToFunctionField_injective U)

theorem stollAffineTower {k : Type} [Field k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [Algebra k C.left.functionField]
    (U : C.left.Opens) [Nonempty U] (x : fieldSource k ⟶ C) (hx : pointSupport C x ∈ U)
    [IsScalarTower k (stollStalk C x) C.left.functionField] :
    letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
    IsScalarTower k Γ(C.left,U) C.left.functionField := by
  letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro a
  have hh : C.hom.appLE ⊤ U (by simp) ≫ C.left.presheaf.germ U (pointSupport C x) hx =
      C.hom.appTop ≫ C.left.presheaf.germ ⊤ (pointSupport C x) trivial := by
    simp only [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
    rfl
  have hg : C.left.presheaf.germ U (pointSupport C x) hx (algebraMap k Γ(C.left,U) a) =
      algebraMap k (stollStalk C x) a :=
    congrArg (fun u : Γ(Spec (.of k), ⊤) ⟶ Lie.localRing C x =>
      u ((Scheme.ΓSpecIso (.of k)).inv a)) hh
  rw [IsScalarTower.algebraMap_apply k (stollStalk C x) C.left.functionField,← hg]
  exact C.left.algebraMap_germ_eq_germToFunctionField hx _

end Q484.Curve
