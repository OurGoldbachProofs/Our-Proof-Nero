import LebChebNode
import LebChebReg
import LebChebSing
import LebChebCombine
open Real MeasureTheory Filter
open scoped Real BigOperators
namespace Leb

theorem cheb_expansion :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |integral (zeros n) - mainTerm n| ≤ C / n :=
  cheb_combine (fun h => cheb_node h) reg_integrable reg_error singular_integral

#print axioms cheb_expansion
end Leb
