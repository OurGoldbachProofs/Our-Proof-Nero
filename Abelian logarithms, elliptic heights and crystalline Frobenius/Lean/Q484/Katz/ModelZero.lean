import Q484.Katz.ModelTransport
import Q484.Katz.Normalize

namespace Q484.Katz.ModelData
open Q484.Crystal

variable {F K H : Type} [Field F] [NormedField K] [CharZero F] [CharZero K]
  [DecidableEq K] [Algebra F K] [IsUltrametricDist K] [IsAlgClosed K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  [NormedAddCommGroup H] [NormedSpace ℂ H] (G : ModelData F K)

def scalars (W : WeierstrassCurve K) : Prop :=
  ∀ f : AddMonoid.End W.toAffine.Point, chartEnd W.toAffine f →
    ∃ n : ℤ, ∀ P, f P = n • P

theorem scalar_iff (x y : K) :
    G.family.scalarEnd x y ↔ scalars (shortModel x y) :=
  geometricEnd_surj_iff (shortModel x y).toAffine

theorem zeros {j : K} (h₀ : j ≠ 0) (h₁ : j ≠ 1728) :
    G.family.zeroAt j ↔ G.ordinary (shortCurve j) ∧ G.value (shortCurve j) = 0 := by
  simp only [ShortFamily.zeroAt,ite_eq_right h₀,ite_eq_right h₁,
    ShortFamily.zeroModel,G.family_value]
  rfl

/-- SB 8.3 on the explicit model (7.5). A point endomorphism with
rational charts is tested on all geometric points. -/
theorem classified
    (sb : ∀ (W : WeierstrassCurve K) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → scalars W)
    {j : K} (hz : G.family.zeroAt j) (h₀ : j ≠ 0) (h₁ : j ≠ 1728) :
    G.family.scalarEnd (shortG₂ j) (shortG₃ j) := by
  obtain ⟨ho,hv⟩ := (G.zeros h₀ h₁).mp hz
  letI := shortCurve_elliptic h₀ h₁
  have e : (shortCurve j).j = j := shortCurve_j h₀ h₁
  apply (G.scalar_iff _ _).mpr
  exact sb (shortCurve j) ho hv (e.trans_ne h₀) (e.trans_ne h₁)

theorem exclude (hf : G.formula)
    (hc : ∀ x y, G.family.admissible x y → G.compatible (shortModel x y))
    (cmp : ShortFamily.physical H G.family)
    (sb : ∀ (W : WeierstrassCurve K) [W.IsElliptic], G.ordinary W → G.value W = 0 →
      W.j ≠ 0 → W.j ≠ 1728 → scalars W)
    {j : K} (h₀ : j ≠ 0) (h₁ : j ≠ 1728)
    (ho : G.ordinary (shortCurve j)) (hv : G.value (shortCurve j) = 0) :
    Transcendental ℚ j := by
  have tr := G.transported hc
  intro hj
  obtain ⟨hx,hy⟩ := short_algebraic hj
  have hs := G.classified sb ((G.zeros h₀ h₁).mpr ⟨ho,hv⟩) h₀ h₁
  have ha : G.family.admissible (shortG₂ j) (shortG₃ j) :=
    ⟨shortDisc_ne_zero h₀ h₁,hx,hy,ho,hs⟩
  obtain ⟨hg,u,_,he⟩ := G.family_slope hf hx hy ho
  exact unit_nonzero (G.family.orbit tr (G.family.sampling_of_physical tr cmp) ha)
    hg he ((G.family_value _ _).trans hv)

end Q484.Katz.ModelData
