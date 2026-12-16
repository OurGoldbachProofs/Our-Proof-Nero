import Q484.HeightGrid.OrbitCharts
import Q484.HeightGrid.OrbitCost

namespace Q484.Height
open Q484.Upper Q484.Stopping Q484.Division
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192


theorem orbitCharts_of_ramification (k₁ b : ℕ) (a C₀ E₀ T₀ E₁ : ℝ) (c m₂ D : ℕ)
    {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {aux : ℕ} [NeZero (m₂^k₁)]
    (haux : aux ∣ (m₂^k₁)) (hdv : ∀ l : ↥pool, l.val ∣ (m₂^k₁))
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ (m₂^k₁)) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (d : ℕ)
    (degree : Module.finrank F K ≤ (m₂^k₁)^d)
    (unram : unramifiedOutside F K (S ∪ (m₂^k₁).primeFactors))
    (different : fwDifferentBound F K (S ∪ (m₂^k₁).primeFactors))
    (charts : ∀ (C : ℝ) (E : ℕ), (Module.finrank ℚ K : ℝ) + rootDiscr K ≤ C * (m₂:ℝ)^E →
      OrbitCharts k₁ b a C₀ E₀ T₀ E₁ C E c m₂ D e pool haux hdv eqns comp hc act r y z) :
    OrbitCharts k₁ b a C₀ E₀ T₀ E₁ (divisionBoundConstant F S) (k₁*(d+1))
      c m₂ D e pool haux hdv eqns comp hc act r y z :=
  charts _ _ (orbit_field_cost S hS m₂ k₁ d degree unram different)

end Q484.Height
