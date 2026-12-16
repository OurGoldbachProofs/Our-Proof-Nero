import Q484.Katz.ModelZero
import Q484.Katz.GoodEleven
import Q484.Katz.CountEleven

namespace Q484.Katz.ModelData
noncomputable section
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

def elevenCurve (z : ℤ_[11]) : WeierstrassCurve (PadicComplex 11) :=
  shortCurve (algebraMap ℚ_[11] (PadicComplex 11) (7 + 11 * (z : ℚ_[11])))

/-- The trace and determinant formula for the 11-power Frobenius of the
reduced equation. The point count includes the point at infinity. -/
def frob11 : Prop := ∀ z : ℤ_[11],
  (G.frobenius (elevenCurve z)).det = 11 ∧
    (G.frobenius (elevenCurve z)).trace =
      ((11 + 1 - (pointCount11 (PadicInt.toZMod (integralG₂ z))
        (PadicInt.toZMod (integralG₃ z)) : ℤ) : ℤ) : PadicComplex 11)

theorem ordinary_eleven (h : G.frob11) (z : ℤ_[11]) : G.ordinary (elevenCurve z) := by
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  refine ⟨shortCurve_elliptic h₀ h₁,goodEleven z,?_,?_⟩
  · rw [(h z).1]
    have e : ‖algebraMap ℚ_[11] (PadicComplex 11) 11‖ = ‖(11 : ℚ_[11])‖ :=
      norm_algebraMap' _ _
    rw [map_ofNat] at e
    rw [e]
    exact Padic.norm_p_lt_one (p := 11)
  · rw [(h z).2,trace_reduction,Int.cast_neg,Int.cast_ofNat,norm_neg]
    have e : ‖algebraMap ℚ_[11] (PadicComplex 11) 2‖ = ‖(2 : ℚ_[11])‖ :=
      norm_algebraMap' _ _
    rw [map_ofNat] at e
    rw [e]
    exact Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 11 2)

theorem eleven_zero (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : ShortFamily.physical H G.family) (ht : G.frob11)
    (z : ℤ_[11]) (hz : G.value (elevenCurve z) = 0)
    (hn : scalars (elevenCurve z)) :
    Transcendental ℚ (7 + 11 * (z : ℚ_[11])) := by
  have ho := G.ordinary_eleven ht z
  intro hj
  have hj' : IsAlgebraic ℚ (algebraMap ℚ_[11] (PadicComplex 11) (7 + 11 * (z : ℚ_[11]))) :=
    (hj.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] (PadicComplex 11))).isAlgebraic
  obtain ⟨h₂,h₃⟩ := short_algebraic hj'
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  let j := algebraMap ℚ_[11] (PadicComplex 11) (7 + 11 * (z : ℚ_[11]))
  have ha : G.family.admissible (shortG₂ j) (shortG₃ j) :=
    ⟨shortDisc_ne_zero h₀ h₁,h₂,h₃,ho,(G.scalar_iff _ _).mpr hn⟩
  have tr := G.transported hc
  obtain ⟨hg,u,_,he⟩ := G.family_slope hf h₂ h₃ ho
  exact unit_nonzero (G.family.orbit tr (G.family.sampling_of_physical tr cmp) ha)
    hg he ((G.family_value _ _).trans hz)

def elevenZeroAt (j : ℚ_[11]) : Prop :=
  (∃ z : ℤ_[11], j = 7 + 11 * (z : ℚ_[11])) ∧
    G.value (shortCurve (algebraMap ℚ_[11] (PadicComplex 11) j)) = 0

theorem eleven_unique_transcendental (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : ShortFamily.physical H G.family) (ht : G.frob11)
    (example77 : ∃! j : ℚ_[11], G.elevenZeroAt j)
    (nonCM : ∀ j, G.elevenZeroAt j →
      scalars (shortCurve (algebraMap ℚ_[11] (PadicComplex 11) j))) :
    ∃! j : ℚ_[11], G.elevenZeroAt j ∧ Transcendental ℚ j := by
  obtain ⟨j,hj,hu⟩ := example77
  refine ⟨j,⟨hj,?_⟩,fun y hy => hu y hy.1⟩
  have hn := nonCM j hj
  obtain ⟨⟨z,rfl⟩,hz⟩ := hj
  exact G.eleven_zero hf hc cmp ht z hz hn

end
end Q484.Katz.ModelData
