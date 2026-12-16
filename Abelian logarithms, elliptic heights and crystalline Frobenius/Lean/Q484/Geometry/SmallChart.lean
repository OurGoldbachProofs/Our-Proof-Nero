import Q484.Geometry.CompactPieces
import Q484.Geometry.UniversalStatement

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
namespace VectorExtension

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [TopologicalSpace L]
    {A : AbelianVariety K} (E : VectorExtension A)

abbrev ambientPoints (L : Type) [Field L] [Algebra K L] :=
  schemePoints E.total (Over.mk (fieldSpecMap K L))

@[instance_reducible] def ambientTopology : TopologicalSpace (E.ambientPoints L) :=
  fieldPointTopology L E.total

attribute [local instance] ambientTopology

theorem small_chart_of_compact_pieces [IsTopologicalAddGroup (E.ambientPoints L)]
    (basis : ∀ W ∈ 𝓝 (0 : E.ambientPoints L), ∃ H : AddSubgroup (E.ambientPoints L),
      IsOpen (H : Set (E.ambientPoints L)) ∧ (H : Set (E.ambientPoints L)) ⊆ W)
    (compact : ∀ x : E.points, ∃ H : AddSubgroup (E.ambientPoints L),
      IsCompact (H : Set (E.ambientPoints L)) ∧
        restrictPoints E.total (fieldPointArrow K L) x ∈ H)
    {ρ : Type} [Fintype ρ] (C : E.parameters ρ) :
    ∃ U : AddSubgroup E.points, (∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U) ∧
      ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ U := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  let W := {y : E.ambientPoints L | y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U}
  have hw : IsOpen W := fieldPoint_domain_open (A := E.total) (L := L) C.U
  have hpoint (x : E.points) : i x ∈ W ↔ pointSupport E.total x.toMul ∈ C.U := by
    change x.toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U ↔
      x.toMul.left (⊥ : PrimeSpectrum K) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
  have hz : (0 : E.ambientPoints L) ∈ W := by
    rw [← map_zero i]
    exact (hpoint 0).mpr C.he
  obtain ⟨H,ho,hs⟩ := basis W (hw.mem_nhds hz)
  refine ⟨H.comap i, fun y => (hpoint y).mp (hs y.property), ?_⟩
  intro x
  obtain ⟨B,hb,hx⟩ := compact x
  let : CompactSpace B := isCompact_iff_compactSpace.mp hb
  obtain ⟨m,hm,hmem⟩ := compact_image_positive_multiple B.subtype continuous_subtype_val
    H ho (i x) ⟨⟨i x,hx⟩,rfl⟩
  refine ⟨m,hm,?_⟩
  change i (m • x) ∈ H
  rwa [map_nsmul]

end
end VectorExtension
end Q484.Geometry

