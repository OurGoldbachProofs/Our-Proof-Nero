import Q484.Rank.ExpGerm
import Q484.Local.TranslateGerm
import Q484.Geometry.SectionExtension

namespace Q484.Rank
open Q484.Geometry Filter Topology AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

attribute [local instance] AbelianVariety.ambientTopology

theorem padicSection_zero (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    (U : A.variety.left.Opens) (hU : pointSupport A.variety A.origin ∈ U)
    (s : Γ(A.variety.left, U)) :
    padicSection A p U s 0 = algebraMap ℚ ℚ_[p] (sectionValue U s A.origin.left hU) := by
  have hx := (padicSection_mem A p U hU).self_of_nhds
  rw [← map_zero (A.extend ℚ_[p])] at hx ⊢
  rw [padicSection, dite_eq_left hx]
  exact sectionValue_fieldSpecMap U s A.origin.left hx hU

theorem expGerm_zero (A : AbelianVariety ℚ) (p : ℕ) [Fact p.Prime]
    {ρ : Type} [Fintype ρ] (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (a : Lie.localRing A.variety A.origin) (f : (ρ → ℚ_[p]) → ℚ_[p])
    (hf : (↑f : Germ (𝓝 (0 : ρ → ℚ_[p])) ℚ_[p]) = expGerm A p exp he h0 a) :
    f 0 = algebraMap ℚ ℚ_[p] (Lie.augmentation A.variety A.origin a) := by
  obtain ⟨U, hU, s, hs⟩ := A.variety.left.presheaf.exists_germ_eq a
  rw [← hs, expGerm_apply, padicGerm_section, Germ.coe_compTendsto] at hf
  have hz := (Germ.coe_eq.mp hf).self_of_nhds
  rw [← hs, Q484.Local.germ_augmentation_section]
  change f 0 = padicSection A p U s (exp 0) at hz
  rw [hz, h0, padicSection_zero A p U hU]

end Q484.Rank
