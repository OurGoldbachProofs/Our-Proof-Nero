import Q473Plus.Exact.ExpFormal
import Q473Plus.Exact.CauchyLine

namespace Q473Plus.Exact
open Filter Topology NormedSpace Q473Plus.Cad Finset
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

noncomputable def expCoeffs (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    (x : A) (n : ℕ) : A := (n.factorial : ℚ_[p])⁻¹ • x^n

noncomputable def orderedConvolution (u v : ℕ → A) (n : ℕ) : A :=
  ∑ ij ∈ antidiagonal n, u ij.1 * v ij.2

theorem expProductSeries (hr : 0 < (expSeries ℚ_[p] A).radius) (x y : A) :
    HasFPowerSeriesAt (fun t : ℚ_[p] => exp (t • x) * exp (t • y))
      (coefficientSeries ℚ_[p] (orderedConvolution (expCoeffs p x) (expCoeffs p y))) 0 := by
  unfold orderedConvolution expCoeffs
  simpa only [orderedConvolution,expLineCoeff,expCoeffs] using
    cauchyLine (expLine hr x) (expLine hr y)

theorem expCommSeries (hr : 0 < (expSeries ℚ_[p] A).radius) (x y : A) :
    HasFPowerSeriesAt (fun t : ℚ_[p] =>
      exp (t • x) * exp (t • y) * exp (-(t • x)) * exp (-(t • y)))
      (coefficientSeries ℚ_[p] (orderedConvolution (orderedConvolution
        (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
        (expCoeffs p (-y)))) 0 := by
  unfold orderedConvolution expCoeffs
  simpa only [orderedConvolution,coefficientSeries_coeff,expLineCoeff,expCoeffs,smul_neg] using
    cauchyLine (cauchyLine (expProductSeries hr x y) (expLine hr (-x))) (expLine hr (-y))

end Q473Plus.Exact
