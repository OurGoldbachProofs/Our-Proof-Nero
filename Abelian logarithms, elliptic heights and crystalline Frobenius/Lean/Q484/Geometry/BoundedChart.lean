import Q484.Geometry.AmbientCompact
import Q484.Geometry.SectionScalar

open CategoryTheory AlgebraicGeometry Filter Topology TopologicalSpace
namespace Q484.Geometry
noncomputable section

attribute [local instance] fieldPointTopology sectionAlgebra
variable {K : Type} [Field K]

set_option maxHeartbeats 1000000 in
theorem bounded_chart_isCompact (T : Over (Spec (.of K))) [IsAffine T.left]
    (L : Type) [NontriviallyNormedField L] [ProperSpace L] [Algebra K L]
    {ι : Type} [Finite ι] (z : ι → Γ(T.left, ⊤))
    (hz : Algebra.adjoin K (Set.range z) = ⊤) :
    IsCompact {x : Over.mk (fieldSpecMap K L) ⟶ T | ∀ i, ‖sectionScalar T L (z i) x‖ ≤ 1} := by
  classical
  let s := (Set.finite_range z).toFinset
  have hs : Algebra.adjoin K (s : Set Γ(T.left, ⊤)) = ⊤ := by
    simpa only [s, Set.Finite.coe_toFinset] using hz
  let D := {f : Γ(T.left, ⊤) →ₐ[K] L // ∀ a ∈ s, ‖f a‖ ≤ 1}
  let _ : TopologicalSpace D := TopologicalSpace.induced (fun f : D => ⇑f.val) inferInstance
  let _ : CompactSpace D := bounded_evaluations (L := L) s hs (fun _ => 1)
  have hu := isAffineOpen_top T.left
  let p : D → (Over.mk (fieldSpecMap K L) ⟶ T) := fun f =>
    Over.homMk (Spec.map (CommRingCat.ofHom f.val.toRingHom) ≫ hu.fromSpec) (by
      rw [Category.assoc, sectionAlgebra_fromSpec (A := T) ⊤ hu, ← Spec.map_comp]
      unfold fieldSpecMap
      apply congrArg Spec.map
      ext k
      exact f.val.commutes k)
  have cp : Continuous p := by
    apply continuous_of_local_affine
    intro x
    refine ⟨.of Γ(T.left, ⊤), hu.fromSpec, fun f => f.val.toRingHom, ?_,
      Eventually.of_forall fun _ => rfl⟩
    intro a
    have h : Continuous (fun f : D => ⇑f.val) := continuous_induced_dom
    exact ((continuous_apply a).comp h).continuousAt
  apply (isCompact_range cp).of_isClosed_subset
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (sectionScalar_continuous T L (z i)).norm continuous_const
  intro x hx
  have hb : ∀ a ∈ s, ‖ambientEval ⊤ x trivial a‖ ≤ 1 := by
    intro a ha
    obtain ⟨i,rfl⟩ := (Set.Finite.mem_toFinset (Set.finite_range z)).mp ha
    change ‖sectionValue ⊤ (z i) x.left trivial‖ ≤ 1
    unfold sectionValue
    have happ : x.left.appLE ⊤ ⊤ (show ⊤ ≤ x.left ⁻¹ᵁ ⊤ from le_rfl) = x.left.appTop :=
      Scheme.Hom.appLE_eq_app x.left (U := ⊤)
    rw [happ]
    exact hx i
  refine ⟨⟨ambientEval ⊤ x trivial,hb⟩, ?_⟩
  apply Over.OverMorphism.ext
  exact ambientEval_fromSpec ⊤ x trivial hu

end
end Q484.Geometry
