import Q484.Smooth.SliceDimension
import Q484.Smooth.SliceEntry
import Q484.Smooth.SliceWord
import Q484.Smooth.SliceDiagonal
import Q484.Smooth.FinalBudget

namespace Q484.Smooth
open Q484.Compression
noncomputable section

variable (N s m H : ℕ)

def testStation (x : ℝ) (t : Fin (m*s) × Bool) :
    Matrix (sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ :=
  Matrix.diagonal fun p => (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊)
    (1/x) t.2 (samplePhase (N := N) p.1 p.2 t.1) : ℂ)

def exactTest (p : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) : ℂ :=
  if p.2.1 = p.2.2 then (if p.1 = p.2.1.2 then 1 else 0) else 0

theorem testStation_error (U : ℕ) (x : ℝ)
    (hx : 1024 ≤ x) (hu : 2*((U:ℝ)^400 + 2*U + 2) ≤ x)
    (hc : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^U)
    (hs : m*s ≤ 2^U) :
    (∑ p, ‖slice (testStation N s m H x) word 1 1 p - exactTest N s m H p‖) ≤
      1 / (2 : ℝ)^(U^400+1) := by
  let a (d : sliceData H m N s) (y w : sliceWords m s) : ℂ :=
    ∏ j, (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊)
      (1/x) (w j) (samplePhase (N := N) d y j) : ℂ)
  let b (_ : sliceData H m N s) (y w : sliceWords m s) : ℂ :=
    if w = y then 1 else 0
  refine le_trans (le_of_eq ?_) ((le_of_eq (sliceEntry_sum a b)).trans ?_)
  · refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨w,i,j⟩
    unfold testStation exactTest
    rw [slice_diagonal, word_prod]
  · simpa only [a, b, ← Complex.ofReal_prod, ← Complex.ofReal_one,
      ← Complex.ofReal_zero, ← apply_ite Complex.ofReal, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using retainedBudget N s m H U x hx hu hc hs

end
end Q484.Smooth
