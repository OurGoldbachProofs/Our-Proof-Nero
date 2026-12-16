import Q484.Readout.AlgebraicJet
namespace Q484.Readout
open MvPolynomial
open scoped Classical
noncomputable section
variable {I F : Type} [Field F] {n : ℕ}
def nodeDerivativePolynomial (D : Fin n → Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (q : MvPolynomial I F) (k : Fin n → ℕ) : MvPolynomial I F :=
  wordCoefficient (fun a : Fin (∑ i, k i) → Fin n =>
    C (((∑ i, k i).factorial : F)⁻¹) * wordDeriv (fun i => D i) a q) k


end
end Q484.Readout

