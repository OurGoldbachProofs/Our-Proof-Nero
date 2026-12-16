import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {ι : Type} (K : Type) [Field K] (i : ι)

private theorem unit_germ_mk (d : ℕ) (g : MvPolynomial ι K)
    (hg : g ∈ grading ι K (d • (1 : ℕ))) (x : space ι K) (hx : x ∈ U K i) :
    IsUnit ((space ι K).presheaf.germ _ x hx
      (sectionEquiv K i (Away.mk (grading ι K) (degree_X K i) d g hg))) ↔
      x ∈ Proj.basicOpen (grading ι K) g := by
  let e := Proj.stalkIso' (grading ι K) x
  refine Iff.trans (MulEquiv.isUnit_map e).symm ?_
  change IsUnit (Proj.stalkIso' (grading ι K) x
    ((ProjectiveSpectrum.Proj.structureSheaf (grading ι K)).presheaf.germ _ x hx
      ((ProjectiveSpectrum.Proj.awayToSection (grading ι K) (X i)).1
        (Away.mk (grading ι K) (degree_X K i) d g hg)))) ↔ _
  rw [Proj.stalkIso'_germ, ← HomogeneousLocalization.isUnit_iff_isUnit_val]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.map_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

/-- The principal open of a specialized form, including forms of degree zero. -/
theorem basicOpen_specialize {d : ℕ} (g : MvPolynomial ι K) (hg : g.IsHomogeneous d) :
    Proj.basicOpen (grading ι K) (X i * g) =
      (space ι K).basicOpen (chartEquiv K i (specialize K i g)) := by
  have hg' : g ∈ grading ι K (d • (1 : ℕ)) := by
    rw [smul_eq_mul, mul_one]
    exact hg
  change _ = (space ι K).basicOpen (sectionEquiv K i (homogenize K i (specialize K i g)))
  rw [← specializeLoc_mk K i d g hg', homogenize_specialize, Proj.basicOpen_mul]
  ext x
  simp only [SetLike.mem_coe, Scheme.mem_basicOpen'']
  exact ⟨fun h => ⟨h.1, (unit_germ_mk K i d g hg' x h.1).mpr h.2⟩,
    fun ⟨hx, h⟩ => ⟨hx, (unit_germ_mk K i d g hg' x hx).mp h⟩⟩

end
end Q484.Projection.ProjectiveChart
