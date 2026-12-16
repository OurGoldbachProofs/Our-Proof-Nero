import Q484.Geometry.ProperCompact
import Q484.Geometry.LocalAffine
import Q484.Geometry.SmallChart

open CategoryTheory AlgebraicGeometry Filter Topology TopologicalSpace
namespace Q484.Geometry
noncomputable section

attribute [local instance] fieldPointTopology sectionAlgebra
variable {K L R : Type} [Field K] [NontriviallyNormedField L] [ProperSpace L]
  [Algebra K L] [CommRing R] [Algebra K R]

/-- A closed bound on each of finitely many generators gives a compact family
of evaluations for the pointwise topology. -/
theorem bounded_evaluations (s : Finset R)
    (hs : Algebra.adjoin K (s : Set R) = ⊤) (r : R → ℝ) :
    let D := {f : R →ₐ[K] L // ∀ a ∈ s, ‖f a‖ ≤ r a}
    let _ : TopologicalSpace D := TopologicalSpace.induced (fun f : D => ⇑f.val) inferInstance
    CompactSpace D := by
  intro D inst
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u _
  let ev : D → R →ₐ[K] L := Subtype.val
  have hb (a : R) : ultraEval u ev a ∈ boundedRing u L := by
    have hm : a ∈ Algebra.adjoin K (s : Set R) := by rw [hs]; trivial
    induction hm using Algebra.adjoin_induction with
    | mem a ha =>
      exact (mem_boundedRing_iff u L _).mpr
        ⟨r a, Eventually.of_forall fun f => f.property a ha⟩
    | algebraMap a =>
      rw [ultraEval_commutes]
      exact (constantHom u L (algebraMap K L a)).property
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let j := (ultraEval u ev).codRestrict (boundedRing u L) hb
  let y : R →ₐ[K] L :=
    { (limitHom u L).comp j with
      commutes' := by
        intro k
        have he : j (algebraMap K R k) = constantHom u L (algebraMap K L k) :=
          Subtype.ext (ultraEval_commutes u ev k)
        change limitHom u L (j (algebraMap K R k)) = _
        rw [he, limitHom_constantHom] }
  have ht (a : R) : Tendsto (fun f : D => ev f a) (u : Filter D) (𝓝 (y a)) :=
    tendsto_limitHom u L (j a) _ rfl
  have hy : ∀ a ∈ s, ‖y a‖ ≤ r a := by
    intro a ha
    exact le_of_tendsto (ht a).norm (Eventually.of_forall fun f => f.property a ha)
  refine ⟨⟨y, hy⟩, Set.mem_univ _, ?_⟩
  change Tendsto id (u : Filter D) (𝓝 (⟨y,hy⟩ : D))
  rw [nhds_induced, tendsto_comap_iff]
  exact tendsto_pi_nhds.mpr ht

set_option maxHeartbeats 1000000 in
theorem finite_type_compact_nhds (A : Over (Spec (.of K))) [LocallyOfFiniteType A.hom]
    (x : Over.mk (fieldSpecMap K L) ⟶ A) :
    ∃ S, S ∈ 𝓝 x ∧ IsCompact S := by
  classical
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : A.left.Opens) from trivial)
  have hf := A.hom.finiteType_appLE (isAffineOpen_top _) hu (by simp)
  have hi : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType := by
    apply RingHom.FiniteType.of_surjective
    intro a
    refine ⟨(Scheme.ΓSpecIso (.of K)).hom a, ?_⟩
    exact congrArg (fun g : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) => g a)
      (Scheme.ΓSpecIso (.of K)).hom_inv_id
  have hft : Algebra.FiniteType K Γ(A.left, U) := hf.comp hi
  obtain ⟨s, hs⟩ := hft
  let e := ambientEval U x hx
  let D := {f : Γ(A.left, U) →ₐ[K] L // ∀ a ∈ s, ‖f a‖ ≤ ‖e a‖ + 1}
  let _ : TopologicalSpace D := TopologicalSpace.induced (fun f : D => ⇑f.val) inferInstance
  let _ : CompactSpace D := bounded_evaluations (L := L) s hs (fun a => ‖e a‖ + 1)
  let p : D → (Over.mk (fieldSpecMap K L) ⟶ A) := fun f =>
    Over.homMk (Spec.map (CommRingCat.ofHom f.val.toRingHom) ≫ hu.fromSpec) (by
      rw [Category.assoc, sectionAlgebra_fromSpec (A := A) U hu, ← Spec.map_comp]
      unfold fieldSpecMap
      apply congrArg Spec.map
      ext k
      exact f.val.commutes k)
  have cp : Continuous p := by
    apply continuous_of_local_affine
    intro z
    refine ⟨.of Γ(A.left, U), hu.fromSpec, fun f => f.val.toRingHom, ?_,
      Eventually.of_forall fun _ => rfl⟩
    intro a
    have h : Continuous (fun f : D => ⇑f.val) := continuous_induced_dom
    exact ((continuous_apply a).comp h).continuousAt
  refine ⟨Set.range p, ?_, isCompact_range cp⟩
  have hb : ∀ᶠ y in 𝓝 x, ∀ a : ↥s, ‖totalEval U x hx y a.val‖ < ‖e a.val‖ + 1 := by
    rw [Filter.eventually_all]
    intro a
    apply (continuousAt_totalEval U x hx a.val).norm.eventually (gt_mem_nhds _)
    change ‖totalEval U x hx x a.val‖ < ‖e a.val‖ + 1
    rw [totalEval_of_mem U x hx x hx]
    exact lt_add_of_pos_right _ zero_lt_one
  have ho := (fieldPoint_isOpen (A := A) (L := L) U 0 Set.univ isOpen_univ).mem_nhds
    (show ∃ h, sectionValue U 0 x.left h ∈ Set.univ from ⟨hx,trivial⟩)
  filter_upwards [ho,hb] with y hy h
  obtain ⟨hy,_⟩ := hy
  refine ⟨⟨totalEval U x hx y, fun a ha => (h ⟨a,ha⟩).le⟩, ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (totalEval U x hx y).toRingHom) ≫ hu.fromSpec = y.left
  rw [totalEval_of_mem U x hx y hy]
  exact ambientEval_fromSpec U y hy hu

namespace VectorExtension
attribute [local instance] ambientTopology
variable {A : AbelianVariety K} (E : VectorExtension A)

theorem ambientWeaklyLocallyCompactSpace : WeaklyLocallyCompactSpace (E.ambientPoints L) := by
  constructor
  intro x
  obtain ⟨S,hs,hc⟩ := finite_type_compact_nhds E.total x.toMul
  exact ⟨S,hc,hs⟩

theorem ambientLocallyCompactSpace [T2Space (E.ambientPoints L)] :
    LocallyCompactSpace (E.ambientPoints L) := by
  let _ : WeaklyLocallyCompactSpace (E.ambientPoints L) := E.ambientWeaklyLocallyCompactSpace
  infer_instance

end VectorExtension
end
end Q484.Geometry
