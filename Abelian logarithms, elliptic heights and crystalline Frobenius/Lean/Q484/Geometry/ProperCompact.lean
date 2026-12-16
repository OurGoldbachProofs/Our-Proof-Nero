import Q484.Geometry.UltraTransfer
import Q484.Geometry.UltraLift
import Q484.Geometry.UltraSpecialization
import Q484.Geometry.UltraChart
import Q484.Geometry.TotalEval

open CategoryTheory AlgebraicGeometry Filter Topology TopologicalSpace
namespace Q484.Geometry
noncomputable section

attribute [local instance] fieldPointTopology sectionAlgebra
variable {K L : Type} [Field K] [NontriviallyNormedField L] [ProperSpace L] [Algebra K L]

set_option maxHeartbeats 1000000 in
theorem proper_ultrafilter_limit (A : Over (Spec (.of K))) [IsProper A.hom]
    (u : Ultrafilter (Over.mk (fieldSpecMap K L) ⟶ A)) :
    ∃ y : Over.mk (fieldSpecMap K L) ⟶ A, (u : Filter _) ≤ 𝓝 y := by
  obtain ⟨U,hU,hu⟩ := exists_ultra_affine A u
  obtain ⟨x,hx⟩ := hu.exists
  let ev := totalEval U x hx
  obtain ⟨y,hy,hbase⟩ := ultraLift (A := A) U hU u ev
  let q : Over.mk (fieldSpecMap K L) ⟶ A :=
    Over.homMk (Spec.map (CommRingCat.ofHom (limitHom u L)) ≫ y) hbase
  refine ⟨q, ?_⟩
  change Tendsto id (u : Filter _) (𝓝 q)
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨W,s,V,hV,rfl⟩ ⟨h0,hv⟩
  obtain ⟨a,ha,hg⟩ := sectionValue_specialization (boundedRing u L) (limitHom u L)
    (limitHom_surjective u L) y W h0 s
  have hval : limitHom u L a ∈ V := ha ▸ hv
  have hgen : ∃ h, sectionValue W s
      (Spec.map (CommRingCat.ofHom (ultraEval u ev)) ≫ hU.fromSpec) h =
        (a : UltraField u L) := by
    rw [← hy]
    exact hg
  obtain ⟨h,hh⟩ := hgen
  obtain ⟨g,hgerm,hrep⟩ := ultraTransfer u ev hU.fromSpec W s h
  have ht := tendsto_limitHom u L a g (hgerm.trans hh)
  filter_upwards [hu,hrep,ht.eventually (hV.mem_nhds hval)] with z hz hr hgz
  have he : Spec.map (CommRingCat.ofHom (ev z).toRingHom) ≫ hU.fromSpec = z.left := by
    unfold ev
    rw [totalEval_of_mem U x hx z hz]
    exact ambientEval_fromSpec U z hz hU
  rw [he] at hr
  obtain ⟨hw,hwv⟩ := hr
  exact ⟨hw, hwv ▸ hgz⟩

theorem proper_fieldPoints_compact (A : Over (Spec (.of K))) [IsProper A.hom]
    (L : Type) [NontriviallyNormedField L] [ProperSpace L] [Algebra K L] :
    CompactSpace (Over.mk (fieldSpecMap K L) ⟶ A) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u _
  obtain ⟨y,hy⟩ := proper_ultrafilter_limit A u
  exact ⟨y,Set.mem_univ _,hy⟩

end
end Q484.Geometry
