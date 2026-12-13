import SymStationarySample
open MeasureTheory Filter Topology
open scoped Classical
namespace SymPrime
noncomputable section

def sumDifference (k i : ℕ) : ℝ := 2 * p k - p (k-i) - p (k+i)
def productDifference (k i : ℕ) : ℝ := (p k : ℝ)^2 - (p (k-i) : ℝ) * p (k+i)

def radius (R : Set ℕ) (L : ℕ → ℕ) (k : ℕ) (σ : ℝ) (i : ℕ) : Prop :=
  i ∈ R ∧ 0 < i ∧ i < k ∧ i ≤ L k ∧ (p (k+i) : ℝ) - p k < Real.sqrt (p k) ∧
    0 < σ * sumDifference k i ∧ 0 < σ * productDifference k i

def harmonic (R : Set ℕ) (L : ℕ → ℕ) (k : ℕ) (σ : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range k).filter (radius R L k σ), (i:ℝ)⁻¹

def proportion (s : Set ℕ) (N : ℕ) : ℝ :=
  (((Finset.Ico N (2*N)).filter (fun k => k ∈ s)).card : ℝ) / N

def density (s : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (fun k => k ∈ s)).card : ℝ) / N) atTop (𝓝 d)

def localEvent (s : Set ℕ) (ω : Ω) : Prop :=
  ∃ U ∈ 𝓝 ω, ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Ico N (2*N), sample N k ∈ U → k ∈ s

def bothSigns (R : Set ℕ) (ω : Ω) : Prop :=
  ∀ B : ℝ, ¬ bad R 1 B ω ∧ ¬ bad R (-1) B ω

end
end SymPrime
