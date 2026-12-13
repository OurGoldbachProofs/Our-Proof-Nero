import LebReduction
import LebNear
import LebNearDisk
import LebNearDerivative
import LebSets
import LebFarFinal
import LebRecipMom
import LebRecipBound
import LebRecipProduct
import LebReflectMassUpper
import LebReflectCircleDeriv
import LebExamplesAll
open Real Filter Asymptotics Topology
namespace Leb

/-- Uniform comparison over all distinct configurations in the closed interval. -/
theorem comparison :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
      (Function.Injective x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
      integral (zeros n) - C * (Real.log n ^ 2 / n) ≤ integral x :=
  comparison_reduction near_comparison far_comparison

theorem comparison_sets :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ X : Finset ℝ, X.card = n →
      (∀ z ∈ X, z ∈ Set.Icc (-1 : ℝ) 1) →
      integral (zeros n) - C * (Real.log n ^ 2 / n) ≤ setIntegral X := by
  obtain ⟨C,hC⟩ := comparison
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  intro X hc hs
  obtain ⟨x,hx,eq⟩ := set_representation hc hs
  rw [← eq]
  exact hn x hx

/-- The extremal integral, with the logarithmic coefficient and the constant term. -/
theorem minimum_asymptotic :
    (fun n => minimum n - (8 / π ^ 2 * Real.log n + constant))
      =O[atTop] (fun n => Real.log n ^ 2 / (n:ℝ)) :=
  minimum_reduction comparison

theorem minimum_error : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |minimum n - mainTerm n| ≤ C * rate n :=
  minimum_of_comparison cheb_expansion comparison

theorem additive : Tendsto (fun n => integral (zeros n) - minimum n) atTop (𝓝 0) :=
  additive_reduction comparison

theorem relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Good x →
      (1 - ε) * integral (zeros n) ≤ integral x :=
  relative_reduction comparison hε

theorem dyadic_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      |minimum (2^m) - (8 * Real.log 2 / π^2 * m + constant)| ≤ C * (m^2 * (1/2:ℝ)^m) :=
  Examples.dyadic_expansion minimum_error

theorem dyadic_increments :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
      |minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2| ≤
        C * (m^2 * (1/2:ℝ)^m) :=
  Examples.dyadic_increments minimum_error

theorem accumulated_sum :
    (∑' m : ℕ, (minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2)) = constant - 2 ∧
    |(∑' m : ℕ, (minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2)) + 0.5830| < 0.00005 :=
  Examples.accumulated_sum minimum_error

theorem doubling_limit : Tendsto (fun m : ℕ => minimum (2^(m+1)) - minimum (2^m))
    atTop (𝓝 (8 * Real.log 2 / π^2)) := Examples.dyadic_tendsto minimum_error

theorem doubling_sum :
    HasSum (fun m : ℕ => minimum (2^(m+1)) - minimum (2^m) - 8 * Real.log 2 / π^2)
      (constant - 2) := Examples.dyadic_sum minimum_error

#print axioms comparison
#print axioms comparison_sets
#print axioms minimum_set
#print axioms minimum_asymptotic
#print axioms minimum_attained
#print axioms additive
#print axioms relative
#print axioms doubling_sum
#print axioms Examples.constant_bounds
end Leb
