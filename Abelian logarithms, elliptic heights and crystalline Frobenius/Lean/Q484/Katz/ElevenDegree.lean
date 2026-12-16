import Q484.Katz.DegreeZero
import Q484.Katz.ModelEleven

namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem eleven_degree (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))
    (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : G.family.physicalByDegree) (ht : G.frob11)
    (example77 : ∃! j : ℚ_[11], G.elevenZeroAt j)
    (nonCM : ∀ j, G.elevenZeroAt j →
      scalars (shortCurve (algebraMap ℚ_[11] (PadicComplex 11) j))) :
    ∃! j : ℚ_[11], G.elevenZeroAt j ∧ Transcendental ℚ j := by
  obtain ⟨j,hj,hu⟩ := example77
  refine ⟨j,⟨hj,?_⟩,fun y hy => hu y hy.1⟩
  have hn := nonCM j hj
  obtain ⟨⟨z,rfl⟩,hz⟩ := hj
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  intro ha
  apply G.exclude_by_degree hf hc cmp h₀ h₁ (G.ordinary_eleven ht z) hz hn
  exact (ha.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] (PadicComplex 11))).isAlgebraic

end Q484.Katz.ModelData
