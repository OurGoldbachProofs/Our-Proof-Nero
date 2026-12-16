import Q484.Rank.BaseReduced
import Q484.Geometry.Milne
import Q484.Spread.Group

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open MonObj MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj

namespace Q484.Projection

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

/-- A connected Noetherian Jacobson space homogeneous on closed points
is irreducible. An open piece of one component translates to an irreducible
neighborhood of every closed point. -/
theorem irreducible_of_closed_transitive (X : Type*) [TopologicalSpace X]
    [ConnectedSpace X] [TopologicalSpace.NoetherianSpace X] [JacobsonSpace X]
    (h : ∀ x ∈ closedPoints X, ∀ y ∈ closedPoints X, ∃ e : X ≃ₜ X, e x = y) :
    IrreducibleSpace X := by
  classical
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  let U := (⋃₀ (irreducibleComponents X \ {irreducibleComponent z}))ᶜ
  have hu : IsOpen U := by
    unfold U
    rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hc : closure U = irreducibleComponent z :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      _ (irreducibleComponent_mem_irreducibleComponents z)
  have hir : IsIrreducible U := by
    rw [← isIrreducible_iff_closure, hc]
    exact isIrreducible_irreducibleComponent
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hir.nonempty hu.isLocallyClosed
  have ho : IsOpen (closure U) := by
    rw [← interior_eq_iff_isOpen]
    apply Set.Subset.antisymm interior_subset
    by_contra hg
    have hbad : (closure U ∩ (interior (closure U))ᶜ).Nonempty := by
      obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp hg
      exact ⟨a, ha, ha'⟩
    obtain ⟨y, ⟨hy, hy'⟩, hyc⟩ := nonempty_inter_closedPoints hbad
      (isClosed_closure.inter isOpen_interior.isClosed_compl).isLocallyClosed
    obtain ⟨e, rfl⟩ := h x hxc y hyc
    have hv := e.isOpenMap U hu
    have hi := hir.image e e.continuous.continuousOn
    have hx' : e x ∈ e '' U := Set.mem_image_of_mem e hx
    have hn : (e '' U ∩ U).Nonempty := mem_closure_iff.mp hy _ hv hx'
    exact hy' (interior_maximal
      ((subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 hu hn).trans
        (closure_mono Set.inter_subset_right)) hv hx')
  have hall : closure U = Set.univ :=
    (show IsClopen (closure U) from ⟨isClosed_closure, ho⟩).eq_univ hir.closure.nonempty
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set X)
  rw [← hall]
  exact hir.closure

theorem irreducible_group_over_closed {K : Type} [Field K] [IsAlgClosed K]
    {G : Scheme.{0}} (f : G ⟶ Spec (.of K)) [GrpObj (Over.mk f)]
    [LocallyOfFiniteType f] [CompactSpace G] [ConnectedSpace G] : IrreducibleSpace G := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have : AlgebraicGeometry.IsNoetherian G :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  apply irreducible_of_closed_transitive
  intro x hx y hy
  let a : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hx⟩).2
  let b : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hy⟩).2
  let e := (GrpObj.mulRight (A := Over.mk f) a).symm ≪≫ GrpObj.mulRight (A := Over.mk f) b
  have he : a ≫ e.hom = b := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, e]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  refine ⟨e.hom.left.homeomorph, ?_⟩
  change e.hom.left x = y
  simpa [a, b, pointEquivClosedPoint] using congr(($he).left (IsLocalRing.closedPoint K))

theorem abelian_integral {F : Type} [Field F] (A : AbelianVariety F) :
    AlgebraicGeometry.IsIntegral A.variety.left := by
  let g := fieldSpecMap F (AlgebraicClosure F)
  have : ConnectedSpace ↥(pullback A.variety.hom g : Scheme.{0}) := A.connected
  have : CompactSpace ↥(pullback A.variety.hom g : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd A.variety.hom g)
  have : GrpObj (Over.mk (pullback.snd A.variety.hom g)) :=
    Q484.Spread.baseChangeGroup (AlgebraicClosure F) A.variety
  have := irreducible_group_over_closed (pullback.snd A.variety.hom g)
  have : Surjective g := by
    refine (show Flat g ∧ Surjective g from ?_).2
    apply (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))).mpr
    change (algebraMap F (AlgebraicClosure F)).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have hi : IrreducibleSpace A.variety.left :=
    (pullback.fst A.variety.hom g).surjective.irreducibleSpace
      (pullback.fst A.variety.hom g).continuous
  have := Q484.Rank.reduced_smooth_scheme A.variety.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Q484.Projection
