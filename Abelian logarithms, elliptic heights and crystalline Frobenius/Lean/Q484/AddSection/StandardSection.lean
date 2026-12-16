import Q484.AddGraph.Standard
import Q484.AddSection.ChartSection

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]

abbrev standardObject (i : I) := chartObj A e (fun _ => i) 0

abbrev standardMap (i : I) : standardObject A e i ⟶ A.variety :=
  chartMap A e (fun _ => i) 0

theorem standardMap_cancel (i : I) {T : Over (Spec (.of K))}
    {u v : T ⟶ standardObject A e i}
    (h : u ≫ standardMap A e i = v ≫ standardMap A e i) : u = v := by
  apply Over.OverMorphism.ext
  apply (cancel_mono ((affine_U K i).preimage e).fromSpec).mp
  exact congrArg (fun f : T ⟶ A.variety => f.left) h

variable {A e}

/-- A single family of sections for the standard opens. On every chart
containing the origin its section is normalized at the unique lift. -/
theorem standardSections (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] :
    ∃ s : ∀ i, standardObject A e i ⟶ E.total,
      (∀ i, s i ≫ E.projection = standardMap A e i) ∧
      ∀ i (u : fieldSource K ⟶ standardObject A e i),
        u ≫ standardMap A e i = 1 → u ≫ s i = 1 := by
  have localSection (i : I) : ∃ s : standardObject A e i ⟶ E.total,
      s ≫ E.projection = standardMap A e i ∧
      ∀ u : fieldSource K ⟶ standardObject A e i, u ≫ standardMap A e i = 1 → u ≫ s = 1 := by
    have : IsAffine (standardObject A e i).left := by
      change IsAffine (Spec (.of (rings A e (fun _ => i) 0)))
      infer_instance
    by_cases h : ∃ u : fieldSource K ⟶ standardObject A e i, u ≫ standardMap A e i = 1
    · obtain ⟨u, hu⟩ := h
      obtain ⟨s, hs, hs0⟩ := pointedChartSection E (standardMap A e i) u hu
      refine ⟨s, hs, fun v hv => ?_⟩
      rw [standardMap_cancel A e i (hv.trans hu.symm), hs0]
    · obtain ⟨s, hs⟩ := chartSection E (standardMap A e i)
      exact ⟨s, hs, fun u hu => (h ⟨u, hu⟩).elim⟩
  exact ⟨fun i => (localSection i).choose, fun i => (localSection i).choose_spec.1,
    fun i => (localSection i).choose_spec.2⟩

end
end Q484.AddSection
