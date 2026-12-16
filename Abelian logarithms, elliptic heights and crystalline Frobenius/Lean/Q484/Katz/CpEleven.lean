import Q484.Katz.Corollary

namespace Q484.Katz

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev ElevenFamily := ShortFamily (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11)

def mohaDisc (D : ElevenFamily) (j : ℚ_[11]) : Prop :=
  (∃ z : ℤ_[11], j = 7 + 11 * (z : ℚ_[11])) ∧
  D.zeroAt (algebraMap ℚ_[11] (PadicComplex 11) j)

/-- Mohajer, Example 7.7 gives the unique zero and its absence of CM.
This specialization needs no zero classification at other primes. -/
theorem eleven_unique (D : ElevenFamily) (hs : D.slopeZero)
    (tr : D.transport) (sample : D.sampling)
    (example77 : ∃! j : ℚ_[11], mohaDisc D j)
    (nonCM : ∀ j, mohaDisc D j →
      D.scalarEnd (shortG₂ (algebraMap ℚ_[11] (PadicComplex 11) j))
        (shortG₃ (algebraMap ℚ_[11] (PadicComplex 11) j))) :
    ∃! j : ℚ_[11], mohaDisc D j ∧ Transcendental ℚ j := by
  obtain ⟨j,hj,unique⟩ := example77
  refine ⟨j,⟨hj,?_⟩,fun y hy => unique y hy.1⟩
  have hEnd := nonCM j hj
  obtain ⟨⟨z,rfl⟩,hz⟩ := hj
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  let hom := algebraMap ℚ_[11] (PadicComplex 11)
  have hm : D.zeroModel (shortG₂ (hom (7 + 11 * (z : ℚ_[11]))))
      (shortG₃ (hom (7 + 11 * (z : ℚ_[11])))) := by
    simpa only [ShortFamily.zeroAt,ite_eq_right h₀,ite_eq_right h₁,hom] using hz
  intro h
  have halg : IsAlgebraic ℚ (hom (7 + 11 * (z : ℚ_[11]))) :=
    (h.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] (PadicComplex 11))).isAlgebraic
  obtain ⟨h₂,h₃⟩ := short_algebraic halg
  obtain ⟨hv,u,hu⟩ := D.slope_eigen hs _ _ hm.1
  exact unit_nonzero (D.orbit tr sample
    ⟨shortDisc_ne_zero h₀ h₁,h₂,h₃,hm.1,hEnd⟩) hv hu hm.2

end Q484.Katz
