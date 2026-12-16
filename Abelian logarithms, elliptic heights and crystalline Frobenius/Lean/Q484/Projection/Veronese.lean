import Q484.Projection.VeroneseCompatibility
import Q484.Projection.VeroneseProper
import Q484.Projection.VeroneseClosed
import Q484.Projection.VeroneseRestriction

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart Q484.Geometry
namespace Q484.Projection.Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {ι F : Type} [Field F] (A : AbelianVariety F)
  (e : A.variety.left ⟶ space ι F) [IsClosedImmersion e]
  (he : e ≫ projection ι F = A.variety.hom)

include he

/-- Adjoin a homogeneous form of positive degree as a standard coordinate.
On each original chart the coordinates indexed by pairs recover every affine variable. -/
theorem reembed_map (p : MvPolynomial ι F) {d : ℕ} (hp : p.IsHomogeneous (d+1)) :
    ∃ f : space ι F ⟶ space (Coord ι) F, IsClosedImmersion (e ≫ f) ∧
      (e ≫ f) ≫ projection (Coord ι) F = A.variety.hom ∧
      (∀ i, (U F i).ι ≫ f = fromChart F i (diag i) (chartMap p d i)) ∧
      ∀ k, f ⁻¹ᵁ U F k = Proj.basicOpen (grading ι F) (forms p d k) := by
  obtain ⟨f, hbase, hchart, hpre⟩ := projective_map p d hp
  have h : (e ≫ f) ≫ projection (Coord ι) F = A.variety.hom := by
    rw [Category.assoc, hbase, he]
  have hu (i : ι) : f ⁻¹ᵁ U F (diag i) = U F i := by
    rw [hpre, basicOpen_forms_diag]
  refine ⟨f, ?_, h, hchart, hpre⟩
  · apply closedImmersion_of_cover_image _ (isClosedMap_of_abelian A _ h)
      (fun i : ι => U F (diag i))
    · intro x
      have hx : e x ∈ ⨆ i : ι, U F i := by rw [cover]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      refine ⟨i, ?_⟩
      change e x ∈ f ⁻¹ᵁ U F (diag i)
      rw [hu]
      exact hi
    · intro i
      exact closed_restrict_comp F i (diag i) (chartMap p d i) (chartMap_surjective p d i)
        f (hu i) (hchart i) e

theorem reembed (p : MvPolynomial ι F) {d : ℕ} (hp : p.IsHomogeneous (d+1)) :
    ∃ f : A.variety.left ⟶ space (Coord ι) F, IsClosedImmersion f ∧
      f ≫ projection (Coord ι) F = A.variety.hom ∧
      f ⁻¹ᵁ U F none = e ⁻¹ᵁ Proj.basicOpen (grading ι F) p := by
  obtain ⟨f, hc, h, _, hpre⟩ := reembed_map A e he p hp
  refine ⟨e ≫ f, hc, h, ?_⟩
  rw [Scheme.Hom.comp_preimage, hpre, forms]

/-- The standard-coordinate version of the discriminant open in fixed_coordinates. -/
theorem reembed_open (i : ι) (g : MvPolynomial ι F) {d : ℕ} (hg : g.IsHomogeneous d)
    {V : A.variety.left.Opens}
    (hV : e ⁻¹ᵁ Proj.basicOpen (grading ι F) (X i * g) = V) :
    ∃ f : A.variety.left ⟶ space (Coord ι) F, IsClosedImmersion f ∧
      f ≫ projection (Coord ι) F = A.variety.hom ∧ f ⁻¹ᵁ U F none = V := by
  have hp : (X i * g).IsHomogeneous (d+1) := by
    rw [Nat.add_comm]
    exact (isHomogeneous_X F i).mul hg
  obtain ⟨f, hc, hf, hu⟩ := reembed A e he (X i * g) hp
  exact ⟨f, hc, hf, hu.trans hV⟩

end Q484.Projection.Veronese
