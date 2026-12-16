import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry

theorem affineTower {K : Type} [Field K] {X Y : Over (Spec (.of K))} (f : X ⟶ Y)
    {U : Y.left.Opens} {V : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f.left ⁻¹ᵁ U) :
    ∃ (_ : Algebra K Γ(Y.left, U)) (_ : Algebra K Γ(X.left, V)),
      letI := (f.left.appLE U V e).hom.toAlgebra
      IsScalarTower K Γ(Y.left, U) Γ(X.left, V) ∧
      hU.fromSpec ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap K Γ(Y.left, U))) ∧
      hV.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X.left, V))) := by
  letI := sectionAlgebra (A := Y) U
  letI := ((f.left.appLE U V e).hom.comp (algebraMap K Γ(Y.left, U))).toAlgebra
  letI := (f.left.appLE U V e).hom.toAlgebra
  refine ⟨inferInstance, inferInstance, IsScalarTower.of_algebraMap_eq (fun _ => rfl),
    sectionAlgebra_fromSpec (A := Y) U hU, ?_⟩
  change hV.fromSpec ≫ X.hom = Spec.map
    (CommRingCat.ofHom (algebraMap K Γ(Y.left, U)) ≫ f.left.appLE U V e)
  rw [Spec.map_comp, ← sectionAlgebra_fromSpec (A := Y) U hU, ← Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec f.left hU hV e, Category.assoc, Over.w f]

end Q484.Geometry
