import Q484.Projection.ProjectiveChartRing

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i j : ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem ratio_localizationElem :
    Away.isLocalizationElem (degree_X K i) (degree_X K j) = ratio K i j := by
  unfold Away.isLocalizationElem ratio
  simp only [pow_one]

theorem ratio_preimage :
    (U K i).ι ⁻¹ᵁ (space ι K).basicOpen (sectionEquiv K i (ratio K i j)) =
      (U K i).ι ⁻¹ᵁ U K j := by
  let E := Proj.basicOpenIsoSpec (grading ι K) (X i) (degree_X K i) (by decide)
  have he : E.hom ≫ Proj.awayι (grading ι K) (X i) (degree_X K i) (by decide) =
      (U K i).ι := E.hom_inv_id_assoc _
  have h := Proj.awayι_preimage_basicOpen (grading ι K) (degree_X K i)
    (by decide) (degree_X K j) (by decide)
  rw [ratio_localizationElem] at h
  calc
    _ = E.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (ratio K i j) := by
      change _ = ((U K i).toSpecΓ ≫ Spec.map (Proj.awayToSection (grading ι K) (X i))) ⁻¹ᵁ _
      rw [Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen,
        Scheme.Opens.toSpecΓ_preimage_basicOpen]
      rfl
    _ = _ := by
      rw [← h, ← Scheme.Hom.comp_preimage, he]


theorem ratio_basicOpen :
    (space ι K).basicOpen (sectionEquiv K i (ratio K i j)) = U K i ⊓ U K j := by
  have h := ratio_preimage K i j
  have hmem (x : space ι K) (hx : x ∈ U K i) :
      x ∈ (space ι K).basicOpen (sectionEquiv K i (ratio K i j)) ↔ x ∈ U K j :=
    Iff.of_eq (congrArg (fun V => (⟨x, hx⟩ : (U K i).toScheme) ∈ V) h)
  apply le_antisymm
  · intro x hx
    have hxi := (space ι K).basicOpen_le (sectionEquiv K i (ratio K i j)) hx
    exact ⟨hxi, (hmem x hxi).mp hx⟩
  · exact fun x hx => (hmem x hx.1).mpr hx.2

end
end Q484.Projection.ProjectiveChart
