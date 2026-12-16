import Q473Plus.Exact.WordMatching

namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [CompleteSpace A]

theorem matchLowTerms (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (product : A → A → ℕ → A) (l q : A → A → A)
    (small : ∀ x y (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
      Q.coeff 0 = 0 → (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] (product x y) →
      Q.coeff 1 = l x y ∧ Q.coeff 2 = q x y)
    (terms : ∀ n, 3 ≤ n → ∃ w : List (DynkinTerm n),
      ∀ x y (Q : FormalMultilinearSeries ℚ_[p] ℚ_[p] A),
      Q.coeff 0 = 0 → (expSeries ℚ_[p] A).comp Q = coefficientSeries ℚ_[p] (product x y) →
      Q.coeff n = (w.map fun t => t.value B x y).sum) :
    formalWordIdentity B product
      (fun x y => monomialSeries p 1 (l x y) + monomialSeries p 2 (q x y)) := by
  apply matchDynkinTerms
  intro n
  by_cases hn : 3 ≤ n
  · obtain ⟨w,hw⟩ := terms n hn
    refine ⟨w,?_⟩
    intro x y Q hz he
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    change Q.coeff n = (monomialSeries p 1 (l x y)).coeff n +
      (monomialSeries p 2 (q x y)).coeff n + _
    simp only [monomialSeries,coefficientSeries_coeff,if_neg h1,if_neg h2,zero_add]
    exact hw x y Q hz he
  · refine ⟨[],?_⟩
    intro x y Q hz he
    obtain ⟨h1,h2⟩ := small x y Q hz he
    change Q.coeff n = (monomialSeries p 1 (l x y)).coeff n +
      (monomialSeries p 2 (q x y)).coeff n + _
    have bound : n ≤ 2 := by omega
    interval_cases n <;> simp [monomialSeries,coefficientSeries_coeff,hz,h1,h2]

end Q473Plus.Exact
