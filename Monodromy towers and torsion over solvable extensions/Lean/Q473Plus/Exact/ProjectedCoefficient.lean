import Q473Plus.Exact.UniversalPower
import Q473Plus.Exact.ProjectedLists
namespace Q473Plus.Exact
open Finset NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A]

noncomputable def projectedCoefficient (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (a : ExpWord) (x y : A) (n : ℕ) :=
  (n : ℚ_[p])⁻¹ • ∑ k ∈ Icc 1 n, ((-1 : ℚ_[p])^(k+1) / k) •
    (((a.table.power k) n).map (bracketValue B x y)).sum

theorem projected_high (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (a : ExpWord)
    (inverse : ∀ x y (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
      Q.coeff 0 = 0 → (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] (a.series p x y) →
      ∀ n, 3 ≤ n → Q.coeff n = logCoefficient p (a.series p x y) n)
    (projection : ∀ x y n, 3 ≤ n →
      logCoefficient p (a.series p x y) n = projectedCoefficient B a x y n) :
    highWords B (fun x y => a.series p x y) := by
  intro n hn
  obtain ⟨t,ht⟩ := projected_sum B hn (fun k => a.table.power k n)
  exact ⟨t,fun x y Q h0 hq => (inverse x y Q h0 hq n hn).trans
    ((projection x y n hn).trans (ht x y).symm)⟩

theorem projected_dynkin [CompleteSpace A] (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (inverse : ∀ (f : ℕ → A) (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
      Q.coeff 0 = 0 → (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] f →
      ∀ n, 3 ≤ n → Q.coeff n = logCoefficient p f n)
    (projection : ∀ (a : ExpWord) (x y : A) n, 3 ≤ n →
      logCoefficient p (a.series p x y) n = projectedCoefficient B a x y n) :
    formalDynkin hr B := by
  exact high_dynkin hr B
    (projected_high B .pair (fun x y => inverse _) (projection .pair))
    (projected_high B .commutator (fun x y => inverse _) (projection .commutator))
end Q473Plus.Exact
