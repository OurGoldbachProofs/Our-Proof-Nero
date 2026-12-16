import Q473Plus.Exact.WeightUniformSmall
import Q473Plus.Exact.WeightUniformBlocks
namespace Q473Plus.Exact.Words
open NormedSpace
open scoped commutatorElement
variable {p n r : ℕ} [Fact p.Prime]

    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem weightOperatorBlocks
    (external : uniformMatrixExponential p n (weightOperator p n)) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r)
    (j : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ →* G) (cj : Continuous j) :
    ∃ (e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ)
      (B : ℕ → Subgroup G),
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        (weightOperator p n) (e Z).val = exp ((weightOperator p n) Z) ∧ (weightOperator p n) ((e Z)⁻¹).val.transpose = exp ((weightOperator p n) (-Z.transpose))) ∧
      (∀ h, IsCompact (B h : Set G)) ∧
      (∀ h, (B h : Set G) = (j ∘ e) '' (weightSL (p : ℤ_[p]) n (r*2^h) : Set _)) ∧
      (∀ h, (⁅B h,B h⁆ : Subgroup G).topologicalClosure = B (h+1)) ∧
      (∀ h, ⁅B h,B h⁆ ≤ B (h+1)) := by
  exact weightUniformBlocks (weightOperator p n) (weightOperator_continuous p n)
    (weightOperator_injective p n) (weightOperator_small p n) external hn odd cop hr j cj

end Q473Plus.Exact.Words
