import SymMidpointLaws
import SymHolder
open MeasureTheory Filter Set SymPrime
open scoped Topology
namespace Sym.Midpoint

theorem holder_law : HolderLaw := by
  intro K add top grp t2 comp sc ms bor μ p h ι hc hi α hd S W φ M hs hp hf bound hw mid
  exact SymHolder.holder μ ι hc hi hd hs hp hf bound hw mid

theorem factor_of_average (P : Measure Ω) [IsProbabilityMeasure P]
    (inv : ∀ n, MeasurePreserving (shift n) P P)
    (avg : AverageLaw P)
    {R : Set ℕ} {σ B a : ℝ} {f : Ω → ℝ} {E : Set Ω}
    (hr : Bohr R) (hf : Measurable f) (he : MeasurableSet E) (hp : 0 < P E)
    (sub : ∀ y ∈ E, bad R σ B y)
    (eq : ∀ᵐ y ∂P, ∀ n : ℤ, σ * (y n - a*n) = f (shift n y) - f y) :
    ∃ (d L : ℕ) (π : Ω → (Fin d → AddCircle (1:ℝ))) (α : Fin d → AddCircle (1:ℝ))
      (A : Set Ω), MeasurableSet A ∧ 0 < P A ∧
      (∀ ω ∈ A, ∀ n : ℕ, π (shift n ω) = π ω + n • α) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ s : ℕ, dist (π x) (π y) < ((2:ℝ)⁻¹)^((s+1)*L) →
        |f x - f y| < ((2:ℝ)⁻¹)^s) :=
  factor_of_laws P inv avg holder_law hr hf he hp sub eq

theorem shift_comp (i j : ℤ) (ω : Ω) :
    shift i (shift j ω) = shift (i+j) ω := by
  ext n
  simp only [shift,zero_add,add_assoc]
  ring

theorem shift_zero (ω : Ω) : shift 0 ω = ω := by
  ext n
  simp [shift]

#print axioms factor_of_average
end Sym.Midpoint
