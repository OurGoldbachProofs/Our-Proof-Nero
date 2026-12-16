import Q473Plus.Volume.RestrictionCharts
open Filter Topology Module
namespace Q473Plus.Volume
inductive SectionGrowth (k K : Type) [Field k] [Field K] [Algebra k K] (v : ℝ) : Prop where
  | restriction {P H : ℕ → Type}
    [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, FiniteDimensional k (P i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)] [∀ i, FiniteDimensional k (H i)]
    (f : ∀ i, P i →ₗ[k] H i) (scale : ℕ → ℝ) (hs : ∀ i, 0 ≤ scale i)
    
    (hp : Tendsto (fun i => scale i * finrank k (P i)) atTop (𝓝 v))
    (hh : Tendsto (fun i => scale i * finrank k (H i)) atTop (𝓝 0))
    (localDivisibility : ∀ i, RestrictionCharts k K (f i)) :
    SectionGrowth k K v

theorem SectionGrowth.sections {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    {v : ℝ} (h : SectionGrowth k K v) (hv : 0 < v) : Effect.Atlas.ProjectiveSections k K := by
  cases h with
  | restriction f scale hs hp hh div =>
    obtain ⟨i,x,hx,he⟩ := (hyperplane_kernel f scale hs hv hp hh).exists
    exact ((div i).vanish x hx he).sections
end Q473Plus.Volume
