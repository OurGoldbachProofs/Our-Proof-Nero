import Q484.Geometry.TotalFinite
import Q484.Geometry.SmoothStalk
import Q484.Geometry.Constants
import Q484.Geometry.Infinitesimal
import Q484.Geometry.Augmentation
import Q484.Geometry.SmallChart

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

theorem tangentSurjectiveAt_of_smooth {K : Type} [Field K]
    {X Y : Over (Spec (.of K))} (f : X ⟶ Y) [Smooth f.left] (x : fieldSource K ⟶ X) :
    tangentSurjectiveAt f x :=
  tangentSurjectiveAt_of_formallySmooth f x
    (smooth_stalk_formallySmooth f.left (pointSupport X x))
    (Lie.stalkMap_constants f x) (Lie.augmentation_stalkMap f x)
    (Lie.augmentation_constants Y (x ≫ f))

theorem VectorExtension.adapted_chart {K : Type} [Field K]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]
    (D : A.parameters ρ) (hd : A.goodParameters D) :
    ∃ (n : ℕ) (C : E.parameters (Fin n)) (j : ρ ↪ Fin n)
      (h : C.U ≤ E.projection.left ⁻¹ᵁ D.U), E.goodParameters C ∧
      ∀ i, C.coord (j i) = E.projection.left.appLE D.U C.U h (D.coord i) := by
  have := E.tangent_finite
  exact E.fin_adapted_parameters D hd (tangentSurjectiveAt_of_smooth E.projection E.origin)

attribute [local instance] VectorExtension.ambientTopology

theorem allPlacesAbelian_of_universal_and_topology
    (extensions : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety K),
      ∃ E : VectorExtension A, E.universal)
    (localFields : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety K) (E : VectorExtension A), E.universal →
      ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : TopologicalSpace L),
        IsTopologicalAddGroup (E.ambientPoints L) ∧
        (∀ W ∈ 𝓝 (0 : E.ambientPoints L), ∃ H : AddSubgroup (E.ambientPoints L),
          IsOpen (H : Set (E.ambientPoints L)) ∧ (H : Set (E.ambientPoints L)) ⊆ W) ∧
        ∀ x : E.points, ∃ H : AddSubgroup (E.ambientPoints L),
          IsCompact (H : Set (E.ambientPoints L)) ∧
            restrictPoints E.total (fieldPointArrow K L) x ∈ H)
    (univ : allPlacesUniversalLogarithm) : allPlacesAbelianLogarithm := by
  refine allPlacesAbelian_of_universal ?_ ?_ univ
  · intro K _ _ _ _ A
    obtain ⟨E,he⟩ := extensions K A
    exact ⟨E,he,E.tangent_finite,tangentSurjectiveAt_of_smooth E.projection E.origin⟩
  · intro K _ _ _ _ A E he n C _
    obtain ⟨L,fl,al,tl,tg,basis,compact⟩ := localFields K A E he
    exact E.small_chart_of_compact_pieces (L := L) basis compact C

end Q484.Geometry


