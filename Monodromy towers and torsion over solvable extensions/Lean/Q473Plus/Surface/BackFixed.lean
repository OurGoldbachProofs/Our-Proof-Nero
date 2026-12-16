import Q473Plus.Surface.PullbackImage
import Q473Plus.PrimaryTower

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Surface
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.PrimeBridge

variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))
    {A : AbelianVariety K} (B : PullbackModel A (baseSpecMap F))

theorem closure_back_map :
    ∃ τ : F.fixingSubgroup →* Gal ↥F, ∀ g : F.fixingSubgroup,
      (closureIso F).hom ≫ (Over.map (baseSpecMap F)).map (specAction (τ g)) =
        specAction (show Field.absoluteGaloisGroup K from g.val) ≫ (closureIso F).hom := by
  letI : IsAlgClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top F⟩⟩
  let e := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  let τ : F.fixingSubgroup →* Gal ↥F :=
    { toFun := fun g => e.trans ((F.fixingSubgroupEquiv g).trans e.symm)
      map_one' := by
        apply AlgEquiv.ext
        intro z
        change e.symm (F.fixingSubgroupEquiv 1 (e z)) = z
        rw [map_one]
        exact e.symm_apply_apply _
      map_mul' := by
        intro x y
        apply AlgEquiv.ext
        intro z
        change e.symm (F.fixingSubgroupEquiv (x*y) (e z)) =
          e.symm (F.fixingSubgroupEquiv x (e (e.symm (F.fixingSubgroupEquiv y (e z)))))
        rw [map_mul,e.apply_symm_apply]
        rfl }
  refine ⟨τ,?_⟩
  intro g
  ext1
  change Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (τ g).toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom g.val.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change e (e.symm (F.fixingSubgroupEquiv g (e z))) = F.fixingSubgroupEquiv g (e z)
  exact e.apply_symm_apply _

theorem back_fixed [NumberField ↥F] (x : SolTorsion B.variety) :
    ∃ h : ℕ, ∀ g ∈ Subgroup.derivedSeries F.fixingSubgroup h,
      (show Gal K from g.val) • B.geometricPoints (closureIso F) x.val =
        B.geometricPoints (closureIso F) x.val := by
  obtain ⟨h,hh⟩ := exhausts B.variety x
  obtain ⟨τ,e⟩ := closure_back_map F
  refine ⟨h,?_⟩
  intro g hg
  have fix := derived_fixes_point B.variety (h := h) x.val hh (τ g)
    (Subgroup.map_derivedSeries_le_derivedSeries τ h ⟨g,hg,rfl⟩)
  exact (moment_action F B (τ g) g.val (e g) x.val).symm.trans
    (congrArg (B.geometricPoints (closureIso F)) fix)

end Q473Plus.Surface

