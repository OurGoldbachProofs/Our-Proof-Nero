import Q484.Geometry.Abelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

universe u

namespace Q484.Spread
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K]

/-- An algebraic extension does not change the geometric fibre up to isomorphism. -/
def geometricFibreIso (X : Over (Spec (.of F))) :
    pullback (pullback.snd X.hom (fieldSpecMap F K)) (fieldSpecMap K (AlgebraicClosure K)) ≅
      pullback X.hom (fieldSpecMap F (AlgebraicClosure F)) := by
  let e := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine pullbackLeftPullbackSndIso X.hom (fieldSpecMap F K)
    (fieldSpecMap K (AlgebraicClosure K)) ≪≫
      asIso (pullback.map _ _ _ _ (𝟙 _) i.hom (𝟙 _) (by simp) ?_)
  rw [Category.comp_id]
  change Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap F K)) =
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x).symm.trans
    (e.commutes x).symm

theorem baseChangeConnected (A : AbelianVariety F) :
    ConnectedSpace ↥(pullback (pullback.snd A.variety.hom (fieldSpecMap F K))
      (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{u}) := by
  rw [(geometricFibreIso K A.variety).hom.homeomorph.connectedSpace_iff]
  exact A.connected

end
end Q484.Spread
