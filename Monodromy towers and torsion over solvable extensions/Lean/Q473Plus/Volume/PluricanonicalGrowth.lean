import Q473Plus.Volume.LowerGrowth
open Filter Topology Module
namespace Q473Plus.Volume
inductive PluricanonicalGrowth (k K : Type) [Field k] [Field K] [Algebra k K] (v : ℝ) : Prop where
  | restriction {P H : ℕ → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, FiniteDimensional k (P i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] [∀ i, FiniteDimensional k (H i)]
    (f : ∀ i, P i →ₗ[k] H i) {m : ℕ → ℕ} {r : ℕ} {c C : ℝ}
    (hc : 0 < c) (hm : Tendsto (fun i => (m i : ℝ)) atTop atTop)
    (hp : ∀ i, 0 < m i)
    (top : Tendsto (fun i => c / (m i : ℝ)^(r+1) * finrank k (P i)) atTop (𝓝 v))
    (bound : ∀ᶠ i in atTop, (finrank k (H i) : ℝ) ≤ C * (m i : ℝ)^r)
    (charts : ∀ i, RestrictionCharts k K (f i)) :
    PluricanonicalGrowth k K v

theorem PluricanonicalGrowth.toSections {k K : Type} [Field k] [Field K] [Algebra k K]
    {v : ℝ} (h : PluricanonicalGrowth k K v) : SectionGrowth k K v := by
  cases h with
  | restriction f hc hm hp top bound charts =>
    exact SectionGrowth.restriction f _ (fun i => by positivity) top
      (lower_growth hc.le hm hp _ bound) charts
end Q473Plus.Volume
