import LebBase
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb
def discrepancy (n : ℕ) (t : ℝ) :=
  |smoothA (zeros n) t - 2/π * w t| + |smoothB (zeros n) t - 1/π * w t| + h n + 1/(n:ℝ)^8
end Leb
