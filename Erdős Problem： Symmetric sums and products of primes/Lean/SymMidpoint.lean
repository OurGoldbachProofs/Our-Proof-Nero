import SymMidpointNoBad
import SymAverage
open MeasureTheory Filter Topology SymPrime
namespace Sym.Midpoint

theorem average_law (P : Measure Ω) [IsProbabilityMeasure P]
    (inv : ∀ n, MeasurePreserving (shift n) P P) (erg : Ergodic (shift 1) P) :
    AverageLaw P := by
  intro m t χ hc hn hp
  exact Sym.Average.detect P shift inv shift_comp shift_zero erg t χ hc hn hp

theorem factor (P : Measure Ω) [IsProbabilityMeasure P]
    (inv : ∀ n, MeasurePreserving (shift n) P P)
    (erg : Ergodic (shift 1) P)
    {R : Set ℕ} {σ B a : ℝ} {f : Ω → ℝ} {E : Set Ω}
    (hr : Bohr R) (hf : Measurable f) (he : MeasurableSet E) (hp : 0 < P E)
    (sub : ∀ y ∈ E, bad R σ B y)
    (eq : ∀ᵐ y ∂P, ∀ n : ℤ, σ * (y n - a*n) = f (shift n y) - f y) :
    ∃ (d L : ℕ) (π : Ω → (Fin d → AddCircle (1:ℝ))) (α : Fin d → AddCircle (1:ℝ))
      (A : Set Ω), MeasurableSet A ∧ 0 < P A ∧
      (∀ ω ∈ A, ∀ n : ℕ, π (shift n ω) = π ω + n • α) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ s : ℕ, dist (π x) (π y) < ((2:ℝ)⁻¹)^((s+1)*L) →
        |f x - f y| < ((2:ℝ)⁻¹)^s) :=
  factor_of_average P inv (average_law P inv erg) hr hf he hp sub eq


theorem no_bad (P : Measure Ω) [IsProbabilityMeasure P] (erg : Ergodic (shift 1) P)
    (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω)
    (hi : Integrable (fun ω : Ω => ω 1) P)
    (avoid : ∀ D r q M : ℕ, 0 < D → D + 1 < r → r < q → 0 < M →
      Tendsto (fun s => P {ω | near D r q M s ω}) atTop (𝓝 0))
    {R : Set ℕ} (hr : Bohr R) {σ : ℝ} (hs : σ=1 ∨ σ=-1) (B : ℝ) :
    P {ω | bad R σ B ω} = 0 :=
  no_bad_of_average P erg (average_law P (stationary_all erg.toMeasurePreserving) erg)
    mon hi avoid hr hs B

#print axioms average_law
#print axioms factor
#print axioms no_bad
end Sym.Midpoint
