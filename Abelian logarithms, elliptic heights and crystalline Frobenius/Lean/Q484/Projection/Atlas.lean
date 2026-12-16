import Q484.Projection.Integral
import Q484.Projection.ProjectiveChart
import Q484.Geometry.Statement

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Projection

open ProjectiveChart

variable {F ι : Type} [Field F] (A : AbelianVariety F)

theorem origin_chart (e : A.variety.left ⟶ space ι F) [IsClosedImmersion e] :
    ∃ i : ι, pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U F i ∧
      IsAffineOpen (e ⁻¹ᵁ U F i) ∧ IsDomain Γ(A.variety.left, e ⁻¹ᵁ U F i) := by
  have hx : e (pointSupport A.variety A.origin) ∈ ⨆ i : ι, U F i := by
    rw [ProjectiveChart.cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have := abelian_integral A
  have : Nonempty (e ⁻¹ᵁ U F i) := ⟨⟨pointSupport A.variety A.origin, hi⟩⟩
  exact ⟨i, hi, (affine_U F i).preimage e, inferInstance⟩

theorem dense_affine_basicOpen {V : A.variety.left.Opens} (hV : IsAffineOpen V)
    (δ : Γ(A.variety.left, V)) (hδ : δ ≠ 0) :
    IsAffineOpen (A.variety.left.basicOpen δ) ∧
      Dense (A.variety.left.basicOpen δ : Set A.variety.left) := by
  have := abelian_integral A
  refine ⟨hV.basicOpen δ, (A.variety.left.basicOpen δ).isOpen.dense ?_⟩
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    (mt (basicOpen_eq_bot_iff δ).mp hδ)

end Q484.Projection
