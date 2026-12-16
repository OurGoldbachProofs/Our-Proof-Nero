import Q473.Variety.ClosureChange

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Surface
open Q473.Variety

variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))

theorem closure_action_back (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hτ : τ ∈ F.fixingSubgroup) :
    ∃ σ : Field.absoluteGaloisGroup ↥F,
      (closureIso F).hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
        specAction (show Field.absoluteGaloisGroup K from τ) ≫ (closureIso F).hom := by
  letI : IsAlgClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top F⟩⟩
  let e := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  let u := F.fixingSubgroupEquiv ⟨τ,hτ⟩
  let σ := e.trans (u.trans e.symm)
  refine ⟨σ,?_⟩
  ext1
  change Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change e (e.symm (u (e z))) = u (e z)
  exact e.apply_symm_apply _

end Q473Plus.Surface
