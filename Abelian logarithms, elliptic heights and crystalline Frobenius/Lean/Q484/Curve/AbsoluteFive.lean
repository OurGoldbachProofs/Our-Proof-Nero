import Q484.Curve.AlgebraicPermutation
import Q484.Curve.QuinticGalois

namespace Q484.Curve
noncomputable section
open Polynomial
open scoped Classical
private abbrev Qbar := AlgebraicClosure ℚ

private abbrev SF := (descentQuintic ℚ).SplittingField
private def incl : SF →ₐ[ℚ] Qbar := IsAlgClosed.lift
local instance : Algebra SF Qbar := incl.toRingHom.toAlgebra
local instance : IsScalarTower ℚ SF Qbar :=
  IsScalarTower.of_algebraMap_eq fun x => (incl.commutes x).symm

private def splitEmbedding (z : QuinticRootSet) : DescentField →ₐ[ℚ] Qbar :=
  incl.comp (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ SF) z.val (mem_rootSet.mp z.property).2)

private theorem splitEmbedding_root (z : QuinticRootSet) :
    splitEmbedding z descentTheta = incl z.val := by
  exact congrArg incl (AdjoinRoot.liftAlgHom_root (descentQuintic ℚ)
    (Algebra.ofId ℚ SF) z.val (mem_rootSet.mp z.property).2)

private def fromSplitRoots : QuinticRootSet ≃ Fin 5 :=
  Equiv.ofBijective (algebraicFive.symm ∘ splitEmbedding) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨algebraicFive.symm.injective.comp ?_, by rw [quinticRootCard, Fintype.card_fin]⟩
    intro x y h
    apply Subtype.ext
    apply incl.injective
    change incl x.val = incl y.val
    rw [← splitEmbedding_root, ← splitEmbedding_root, h])

private theorem fromSplitRoots_apply (x : QuinticRootSet) :
    algebraicFive (fromSplitRoots x) descentTheta = incl x.val := by
  change algebraicFive (algebraicFive.symm (splitEmbedding x)) descentTheta = _
  rw [algebraicFive.apply_symm_apply, splitEmbedding_root]

def absoluteFive : (Qbar ≃ₐ[ℚ] Qbar) →* Equiv.Perm (Fin 5) :=
  fromSplitRoots.permCongrHom.toMonoidHom.comp
    (quinticAction.comp (AlgEquiv.restrictNormalHom SF))

theorem absoluteFiveSurjective : Function.Surjective absoluteFive :=
  fromSplitRoots.permCongrHom.surjective.comp
    (quinticGaloisFull.2.comp (AlgEquiv.restrictNormalHom_surjective Qbar))

theorem absoluteFiveApply (σ : Qbar ≃ₐ[ℚ] Qbar) (i : Fin 5) :
    algebraicFive (absoluteFive σ i) = σ.toAlgHom.comp (algebraicFive i) := by
  obtain ⟨x,rfl⟩ := fromSplitRoots.surjective i
  apply AdjoinRoot.algHom_ext
  change algebraicFive (fromSplitRoots (quinticAction (σ.restrictNormal SF)
    (fromSplitRoots.symm (fromSplitRoots x)))) descentTheta =
    σ (algebraicFive (fromSplitRoots x) descentTheta)
  rw [fromSplitRoots.symm_apply_apply, fromSplitRoots_apply, fromSplitRoots_apply]
  exact σ.restrictNormal_commutes SF x.val
theorem absoluteFiveMap (σ : Qbar ≃ₐ[ℚ] Qbar) (i : Fin 5) :
    σ.toRingEquiv.toRingHom.comp (algebraicFiveMap i) = algebraicFiveMap (absoluteFive σ i) := by
  unfold algebraicFiveMap
  rw [absoluteFiveApply]
  rfl

end
end Q484.Curve





