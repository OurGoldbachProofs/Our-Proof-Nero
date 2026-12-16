import Q473Plus.Exact.ExpSecond
import Q473Plus.Exact.ConvolutionTwo
import Q473Plus.Exact.LowMatching

namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [CompleteSpace A]

def highWords (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (product : A → A → ℕ → A) : Prop :=
  ∀ n, 3 ≤ n → ∃ w : List (DynkinTerm n), ∀ x y (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
    Q.coeff 0 = 0 → (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] (product x y) →
    Q.coeff n = (w.map fun t => t.value B x y).sum

theorem highProduct (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (h : highWords B (fun x y => orderedConvolution (expCoeffs p x) (expCoeffs p y))) :
    formalWordIdentity B (fun x y => orderedConvolution (expCoeffs p x) (expCoeffs p y))
      (fun x y => monomialSeries p 1 (x+y) + monomialSeries p 2 ((2 : ℚ_[p])⁻¹ • (x*y-y*x))) := by
  refine matchLowTerms B _ (fun x y => x+y) (fun x y => (2 : ℚ_[p])⁻¹ • (x*y-y*x)) ?_ h
  intro x y Q _ he
  obtain ⟨h1,h2⟩ := expFirstTwo Q _ he
  have a : Q.coeff 1 = x+y := by
    rw [h1,convolution_one]
    norm_num [expCoeffs,add_comm]
  rw [a,productSecond] at h2
  exact ⟨a,add_right_cancel h2⟩

theorem highComm (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (h : highWords B (fun x y => orderedConvolution (orderedConvolution
      (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
      (expCoeffs p (-y)))) :
    formalWordIdentity B (fun x y => orderedConvolution (orderedConvolution
      (orderedConvolution (expCoeffs p x) (expCoeffs p y)) (expCoeffs p (-x)))
      (expCoeffs p (-y))) (fun x y => monomialSeries p 2 (x*y-y*x)) := by
  have zero : monomialSeries p 1 (0 : A) = 0 := by
    ext n
    simp [monomialSeries,coefficientSeries]
  have m := matchLowTerms B _ (fun _ _ => (0 : A)) (fun x y => x*y-y*x)
    (by
      intro x y Q _ he
      obtain ⟨h1,h2⟩ := expFirstTwo Q _ he
      have a : Q.coeff 1 = 0 := by
        rw [h1]
        simp only [convolution_one,convolution_zero]
        norm_num [expCoeffs]
        <;> abel
      rw [a,commSecond] at h2
      exact ⟨a,by simpa using h2⟩) h
  simpa only [zero,zero_add] using m

end Q473Plus.Exact
