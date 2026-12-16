import Q484.Local.DualDerivative
import Q484.Local.DualOpen

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local
noncomputable section

variable {K : Type*} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}

def tangentPoint (v : lieSpace A e) : Spec (.of (DualNumber K)) ⟶ A.left :=
  Spec.map (CommRingCat.ofHom (lieDualPoint v)) ≫ A.left.fromSpecStalk (pointSupport A e)

theorem tangentPoint_zero (v : lieSpace A e) :
    dualZeroSection K ≫ tangentPoint v = e.left := by
  unfold dualZeroSection tangentPoint
  rw [← Spec.map_comp_assoc]
  change Spec.map ((A.left.presheaf.stalkCongr
    (.of_eq (show pointSupport A e = e.left (IsLocalRing.closedPoint K) from
      congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)))).hom ≫
    Scheme.stalkClosedPointTo e.left) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom]
  refine Eq.trans (congrArg (fun f => Spec.map (Scheme.stalkClosedPointTo e.left) ≫ f)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := A.left)
      (x := e.left (IsLocalRing.closedPoint K)) (y := pointSupport A e)
      (specializes_of_eq (congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _))))) ?_
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk e.left

private theorem stalk_base :
    A.left.fromSpecStalk (pointSupport A e) ≫ A.hom =
      Spec.map (CommRingCat.ofHom (Lie.constants A e)) := by
  change _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop ≫
    A.left.presheaf.germ ⊤ (pointSupport A e) trivial)
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Category.assoc, ← Scheme.toSpecΓ_naturality_assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  simp

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem tangentPoint_base (v : lieSpace A e) :
    tangentPoint v ≫ A.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)) := by
  have aug : CommRingCat.ofHom (Lie.constants A e) ≫
      CommRingCat.ofHom (Lie.augmentation A e) = 𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← stalk_base, ← Category.assoc, Spec.map_id]
    have h : Spec.map (CommRingCat.ofHom (Lie.augmentation A e)) ≫
        A.left.fromSpecStalk (pointSupport A e) = e.left := by
      have h' := tangentPoint_zero v
      unfold tangentPoint dualZeroSection at h'
      rw [← Spec.map_comp_assoc] at h'
      exact h'
    rw [h]
    exact Over.w e
  unfold tangentPoint
  rw [Category.assoc, stalk_base, ← Spec.map_comp]
  congr 1
  ext k
  · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom aug) k
  · let d : Derivation K (Lie.localRing A e) K := v
    exact d.map_algebraMap k

end
end Q484.Local
