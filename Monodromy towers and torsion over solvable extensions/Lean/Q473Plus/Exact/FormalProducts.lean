import Q473Plus.Exact.FormalCorrespondence

namespace Q473Plus.Exact
open Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [CompleteSpace A]

theorem commScaling (t : ℚ_[p]) (x y : A) :
    (t • x) * (t • y) - (t • y) * (t • x) = t^2 • (x*y-y*x) := by
  rw [pow_two,mul_smul,smul_sub,smul_sub]
  simp only [smul_mul_assoc,mul_smul_comm]

theorem productLowSeries (x y : A) :
    HasFPowerSeriesAt (fun t : ℚ_[p] => t • x + t • y +
      (2 : ℚ_[p])⁻¹ • ((t • x)*(t • y)-(t • y)*(t • x)))
      (monomialSeries p 1 (x+y) + monomialSeries p 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x))) 0 := by
  apply ((monomialHasSeries (p := p) 1 (x+y)).add
    (monomialHasSeries (p := p) 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x)))).congr
  refine Eventually.of_forall fun t => ?_
  simp only [Pi.add_apply,pow_one,smul_add,commScaling]
  rw [smul_comm (t^2)]

theorem formalProducts (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (prod : formalWordIdentity B
      (fun x y => orderedConvolution (expCoeffs p x) (expCoeffs p y))
      (fun x y => monomialSeries p 1 (x+y) + monomialSeries p 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x))))
    (comm : formalWordIdentity B
      (fun x y => orderedConvolution (orderedConvolution
        (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
        (expCoeffs p (-y)))
      (fun x y => monomialSeries p 2 (x*y-y*x))) :
    formalDynkin hr B := by
  intro F G h
  constructor
  · exact formalCorrespondence hr B _ _ (fun z => exp z.1 * exp z.2)
      (fun z => z.1 + z.2 + (2 : ℚ_[p])⁻¹ • (z.1*z.2-z.2*z.1)) (by simp)
      (expProductSeries hr) (productLowSeries (p := p)) prod F (h.mono fun _ hz => hz.1)
  · refine formalCorrespondence hr B _ _
      (fun z => exp z.1 * exp z.2 * exp (-z.1) * exp (-z.2))
      (fun z => z.1*z.2-z.2*z.1) (by simp) (expCommSeries hr) ?_ comm G
      (h.mono fun _ hz => hz.2)
    intro x y
    apply (monomialHasSeries (p := p) 2 (x*y-y*x)).congr
    exact Eventually.of_forall fun t => (commScaling t x y).symm

end Q473Plus.Exact
