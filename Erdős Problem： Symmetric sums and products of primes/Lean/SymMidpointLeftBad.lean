import SymMidpointLeftCorr
import SymTransferFinite
open MeasureTheory Filter SymPrime
open scoped Classical ENNReal

namespace Sym.Midpoint
theorem harmonic_of_bad {P : Measure Ω} {R : Set ℕ} {σ B a : ℝ}
    {f : Ω → ℝ} {E : Set Ω}
    {m : ℕ} {theta : Fin m → AddCircle (1:ℝ)}
    {U : Set (Fin m → AddCircle (1:ℝ))}
    (bohr : ∀ n : ℕ, n ∈ R ↔ 0 < n ∧ n • theta ∈ U)
    (sub : ∀ y ∈ E, bad R σ B y)
    (eq : ∀ᵐ y ∂P, ∀ n : ℤ, σ * (y n - a*n) = f (shift n y) - f y) :
    ∀ᵐ y ∂P, y ∈ E → (∑' n : ℕ, if n • theta ∈ U ∧ 0 < n ∧
        2*f y < f (shift (-(n:ℤ)) y) + f (shift n y) then (n:ℝ≥0∞)⁻¹ else 0) < ∞ := by
  filter_upwards [eq] with y hy
  intro he
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (SymTransfer.bad_finite (sub y he))
  intro n
  split
  · next h =>
    have e := hy (-(n:ℤ))
    have d := hy (n:ℤ)
    push_cast at e d
    have hp : 0 < σ * (y n + y (-(n:ℤ))) := by
      linarith only [e,d,h.2.2]
    rw [if_pos ⟨(bohr n).mpr ⟨h.2.1,h.1⟩,h.2.1,hp⟩]
  · exact bot_le
#print axioms harmonic_of_bad
end Sym.Midpoint
