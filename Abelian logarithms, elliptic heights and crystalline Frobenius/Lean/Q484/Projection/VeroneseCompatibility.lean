import Q484.Projection.VeroneseCompare
import Q484.Projection.VeroneseExt
import Q484.Projection.VeronesePull
import Q484.Projection.VeroneseGlue

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {ι F : Type} [Field F] (p : MvPolynomial ι F) (d : ℕ)
  (hp : p.IsHomogeneous (d+1))

theorem chart_coord (i : ι) {T : Scheme.{0}} (t : T ⟶ (U F i).toScheme) (k : Coord ι) :
    coord (t ≫ fromChart F i (diag i) (chartMap p d i)) (diag i)
      (fromChart_preimage F i (diag i) (chartMap p d i) t) k =
      homValue (t ≫ (U F i).ι) i (incl_preimage F i t) (forms p d k) := by
  rw [← homValue_X]
  unfold homValue
  rw [pull_fromChart, chartMap_specialize_X]

include hp

theorem compatible (i j : ι) (T : Scheme.{0}) (t : T ⟶ (U F i).toScheme)
    (s : T ⟶ (U F j).toScheme) (h : t ≫ (U F i).ι = s ≫ (U F j).ι) :
    t ≫ fromChart F i (diag i) (chartMap p d i) =
      s ≫ fromChart F j (diag j) (chartMap p d j) := by
  have hj : (t ≫ fromChart F i (diag i) (chartMap p d i)) ⁻¹ᵁ U F (diag j) = ⊤ := by
    rw [Scheme.Hom.comp_preimage, pull_forms p d hp, basicOpen_forms_diag,
      ← Scheme.Hom.comp_preimage, h, incl_preimage]
  refine coord_ext _ _ (diag j) hj (fromChart_preimage F j (diag j) (chartMap p d j) s) ?_ ?_
  · rw [Category.assoc, Category.assoc, fromChart_projection, fromChart_projection,
      ← Category.assoc, h, Category.assoc]
  · intro k
    rw [chart_coord]
    exact compare p d hp i j _ _ h (incl_preimage F i t) (incl_preimage F j s) _
      (fromChart_preimage F i (diag i) (chartMap p d i) t) hj (chart_coord p d i t) k

theorem projective_map :
    ∃ f : space ι F ⟶ space (Coord ι) F,
      f ≫ projection (Coord ι) F = projection ι F ∧
      (∀ i, (U F i).ι ≫ f = fromChart F i (diag i) (chartMap p d i)) ∧
      ∀ k, f ⁻¹ᵁ U F k = Proj.basicOpen (grading ι F) (forms p d k) := by
  obtain ⟨f, hf⟩ := glue (U F) (cover ι F)
    (fun i => fromChart F i (diag i) (chartMap p d i)) (compatible p d hp)
  refine ⟨f, hom_ext (U F) (cover ι F) _ _ ?_, hf, ?_⟩
  · intro i
    rw [← Category.assoc, hf, fromChart_projection]
  · intro k
    symm
    apply preimage_eq (U F) (cover ι F)
    intro i
    rw [hf, pull_forms p d hp]

end Q484.Projection.Veronese
