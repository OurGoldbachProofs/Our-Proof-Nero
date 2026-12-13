import Mathlib
open MeasureTheory Filter
open scoped Topology
namespace Sym.Midpoint
variable {Ω : Type*} [MeasurableSpace Ω]
def CorrZero (P : Measure Ω) (shift : ℤ → Ω → Ω) {m : ℕ}
    (theta : Fin m → AddCircle (1:ℝ)) (χ : (Fin m → AddCircle (1:ℝ)) → ℝ) (A B C : Set Ω) : Prop :=
  Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    χ (n • theta) * P.real ((shift (-(n:ℤ)) ⁻¹' A) ∩ B ∩ (shift (n:ℤ) ⁻¹' C))) atTop (𝓝 0)

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [MeasurableSpace K]
def Detect (P : Measure Ω) (shift : ℤ → Ω → Ω) {m : ℕ}
    (theta : Fin m → AddCircle (1:ℝ)) (χ : (Fin m → AddCircle (1:ℝ)) → ℝ)
    (μ : Measure K) (proj : Set Ω → K → ℝ) : Prop :=
  ∃ W ∈ 𝓝 (0:K), ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    CorrZero P shift theta χ A B C → ∀ h ∈ W, ∀ᵐ x ∂μ,
      proj A (x-h) * proj B x * proj C (x+h) = 0
end Sym.Midpoint
