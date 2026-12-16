import Mathlib

namespace Q484.CrystalFull
noncomputable section
open scoped NNReal

variable (p : ℕ) [Fact p.Prime]

abbrev localAlgebraicField := algebraicClosure ℚ (PadicAlgCl p)

def localAlgebraicRing : ValuationSubring (localAlgebraicField p) :=
  (Valued.v : Valuation (PadicAlgCl p) ℝ≥0).valuationSubring.comap
    (algebraMap (localAlgebraicField p) (PadicAlgCl p))

theorem localAlgebraicRing_mem (x : localAlgebraicField p) :
    x ∈ localAlgebraicRing p ↔ ‖(x : PadicAlgCl p)‖ ≤ 1 := Iff.rfl

theorem localAlgebraicRing_p : (p : localAlgebraicField p) ∈ localAlgebraicRing p := by
  rw [← map_natCast (localAlgebraicRing p).toSubring.subtype]
  exact (p : localAlgebraicRing p).property

end
end Q484.CrystalFull


