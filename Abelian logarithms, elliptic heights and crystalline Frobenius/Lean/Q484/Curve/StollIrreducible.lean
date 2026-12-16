import Q484.Curve.StollSchemeSum
import Q484.Geometry.ClosedDense

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace Topology
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem stoll_irreducible_patch {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [Nonempty X] : ∃ S : Set X, IsIrreducible S ∧ (interior S).Nonempty := by
  classical
  obtain ⟨F,hF,hc,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (isClosed_univ : IsClosed (Set.univ : Set X))
  by_contra! bad
  have step (G : Set (Set X)) (fin : G.Finite) (hg : G ⊆ F) :
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ U, x ∉ ⋃₀ G := by
    induction G,fin using Set.Finite.induction_on with
    | empty =>
      intro U _ h
      obtain ⟨x,hx⟩ := h
      exact ⟨x,hx,by simp⟩
    | @insert S G _ _ ih =>
      intro U hu h
      have hs := hg (Set.mem_insert S G)
      have hn : (U ∩ Sᶜ).Nonempty := by
        by_contra h0
        have sub : U ⊆ S := fun x hx => by
          by_contra h'
          exact h0 ⟨x,hx,h'⟩
        have ne := h.mono (interior_maximal sub hu)
        simpa [bad S (hir S hs)] using ne
      obtain ⟨x,⟨hx,hxs⟩,hxg⟩ := ih (Set.Subset.trans (Set.subset_insert S G) hg)
        _ (hu.inter (hc S hs).isOpen_compl) hn
      exact ⟨x,hx,by rw [Set.sUnion_insert]; exact fun h => h.elim hxs hxg⟩
  obtain ⟨x,hx,hx'⟩ := step F hF (Set.Subset.refl _) Set.univ isOpen_univ Set.univ_nonempty
  exact hx' (he ▸ hx)

theorem stoll_group_irreducible {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [NoetherianSpace G] [ConnectedSpace G] (tr : ∀ a : G, Continuous (fun b : G => a + b)) :
    IrreducibleSpace G := by
  obtain ⟨S,hs,z,hz⟩ := stoll_irreducible_patch (X := G)
  rw [irreducibleSpace_def]
  refine ⟨Set.univ_nonempty,?_⟩
  intro U V hu hv
  rintro ⟨a,_,ha⟩ ⟨b,_,hb⟩
  have op : IsOpen (closure U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let T : Set G := (fun w => (z - x) + w) ⁻¹' interior S
    have ht : IsOpen T := isOpen_interior.preimage (tr _)
    have xt : x ∈ T := by simpa [T] using hz
    refine Filter.mem_of_superset (ht.mem_nhds xt) ?_
    have hsub : T ⊆ (fun w => (x-z) + w) '' S := by
      intro y hy
      refine ⟨z-x+y,interior_subset hy,?_⟩
      abel
    have irr := hs.image _ (tr (x-z)).continuousOn
    obtain ⟨u,ut,uu⟩ := mem_closure_iff.mp hx T ht xt
    intro y hy
    apply mem_closure_iff.mpr
    intro W hw wy
    obtain ⟨t,_,tw,tu⟩ := irr.2 W U hw hu ⟨y,hsub hy,wy⟩ ⟨u,hsub ut,uu⟩
    exact ⟨t,tw,tu⟩
  have all := (show IsClopen (closure U) from ⟨isClosed_closure,op⟩).eq_univ ⟨a,subset_closure ha⟩
  obtain ⟨t,tv,tu⟩ := mem_closure_iff.mp (show b ∈ closure U by rw [all]; trivial) V hv hb
  exact ⟨t,trivial,tu,tv⟩

theorem stoll_variety_irreducible {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k) :
    IrreducibleSpace A.variety.left := by
  letI := A.noetherian_points
  letI := A.points_connected
  letI : IrreducibleSpace A.points := stoll_group_irreducible (pointTranslation_continuous A.variety)
  let f := fun x : A.points => pointSupport A.variety x.toMul
  have hs : IsInducing f := ⟨rfl⟩
  have hr : Set.range f = Set.range (pointSupport A.variety) := by
    ext y
    exact ⟨fun ⟨x,hx⟩ => ⟨x.toMul,hx⟩,fun ⟨x,hx⟩ => ⟨Additive.ofMul x,hx⟩⟩
  have h := (IrreducibleSpace.isIrreducible_univ A.points).image f hs.continuous.continuousOn
  rw [Set.image_univ,hr,← isIrreducible_iff_closure,(denseRange_pointSupport A.variety).closure_range] at h
  rw [irreducibleSpace_def]
  exact h

end Q484.Curve

