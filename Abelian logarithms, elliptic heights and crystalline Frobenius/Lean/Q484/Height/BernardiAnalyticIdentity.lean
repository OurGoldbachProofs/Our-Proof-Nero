import Q484.Height.BernardiAnalyticBuild

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

/-- The invariant differential identifies both projective chart coordinates
on a common neighbourhood of the origin. -/
theorem bernardi_analytic_identity {p : ℕ} [Fact p.Prime]
    {E : WeierstrassCurve ℚ_[p]} (a : BernardiAnalytic E)
    {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart E P) :
    ∀ᶠ x in 𝓝 (0 : ℚ_[p]), a.t x = d.parameter x ∧ a.w x = (bernardiAnalyticBuild d).w x := by
  have eq : a.T = d.t ∧ a.W = d.w := a.toInvariant.identify d
  filter_upwards [a.values] with x hx
  have ht := hx.1
  have hw := hx.2.1
  rw [eq.1] at ht
  rw [eq.2] at hw
  exact ⟨ht.1.tsum_eq.symm, hw.1.tsum_eq.symm⟩

end Q484.Height
