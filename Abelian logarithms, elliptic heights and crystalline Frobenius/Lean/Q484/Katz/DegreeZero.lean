import Q484.Katz.ModelZero

namespace Q484.Katz.ModelData

variable {F K : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K] (G : ModelData F K)

theorem exclude_by_degree (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : G.family.physicalByDegree)
    {j : K} (h₀ : j ≠ 0) (h₁ : j ≠ 1728)
    (ho : G.ordinary (shortCurve j)) (hv : G.value (shortCurve j) = 0)
    (hn : scalars (shortCurve j)) : Transcendental ℚ j := by
  intro hj
  obtain ⟨hx,hy⟩ := short_algebraic hj
  have tr := G.transported hc
  have ha : G.family.admissible (shortG₂ j) (shortG₃ j) :=
    ⟨shortDisc_ne_zero h₀ h₁,hx,hy,ho,(G.scalar_iff _ _).mpr hn⟩
  obtain ⟨hg,u,_,he⟩ := G.family_slope hf hx hy ho
  exact unit_nonzero (G.family.orbit tr (G.family.sampling_of_physical_by_degree tr cmp) ha)
    hg he ((G.family_value _ _).trans hv)

end Q484.Katz.ModelData
