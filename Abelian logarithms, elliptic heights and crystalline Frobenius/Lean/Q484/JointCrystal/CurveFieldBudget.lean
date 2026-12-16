import Q484.Division.Level
import Q484.Division.Ramification
import Q484.Quant.DivisionCost

namespace Q484.JointCrystal
open Q484.Division Q484.Quant

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Intersect two division kernels without taking an uncontrolled normal closure.
Apply twice, with one marked kernel and two pure kernels. -/
theorem curve_kernel_budget [IsGalois K L]
    (H J : Subgroup (L ≃ₐ[K] L)) [H.Normal] [J.Normal]
    {N a b : ℕ}
    (hH : let E := IntermediateField.fixedField H
          FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup = H ∧
            Module.finrank K E ≤ N ^ a)
    (hJ : let E := IntermediateField.fixedField J
          FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup = J ∧
            Module.finrank K E ≤ N ^ b) :
    let E := IntermediateField.fixedField (H ⊓ J)
    FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup = H ⊓ J ∧
      Module.finrank K E ≤ N ^ (a + b) := by
  let A := IntermediateField.fixedField H
  let B := IntermediateField.fixedField J
  letI : FiniteDimensional K A := hH.1
  letI : FiniteDimensional K B := hJ.1
  letI : FiniteDimensional K ↥(A ⊔ B) := IntermediateField.finiteDimensional_sup A B
  have sub : (A ⊔ B : IntermediateField K L).fixingSubgroup ≤ H ⊓ J := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    change σ ∈ H ∧ σ ∈ J
    constructor
    · rw [← hH.2.2.1, IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx => hσ x (show x ∈ A ⊔ B from (le_sup_left : A ≤ A ⊔ B) hx)
    · rw [← hJ.2.2.1, IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx => hσ x (show x ∈ A ⊔ B from (le_sup_right : B ≤ A ⊔ B) hx)
  obtain ⟨hf,hn,he⟩ := fixedField_of_contains (H ⊓ J) (A ⊔ B) sub
  refine ⟨hf,hn,he,?_⟩
  have incl : IntermediateField.fixedField (H ⊓ J) ≤ A ⊔ B := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup (A ⊔ B), IntermediateField.mem_fixedField_iff]
    exact fun σ hσ => (IntermediateField.mem_fixedField_iff _ x).mp hx σ (sub hσ)
  rw [pow_add]
  exact (LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (IntermediateField.inclusion incl).toLinearMap from (IntermediateField.inclusion incl).injective)).trans
    ((IntermediateField.finrank_sup_le A B).trans (Nat.mul_le_mul hH.2.2.2 hJ.2.2.2))

theorem curve_field_budget [NumberField K] [NumberField L] [IsScalarTower ℚ K L]
    [IsGalois K L] (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    {N m k b : ℕ} (hN : 0 < N) (hm : 0 < m) (hc : divisionBoundConstant K S ≤ (m : ℝ))
    (hn : N ≤ m ^ k) (hd : Module.finrank K L ≤ N ^ b)
    (hu : unramifiedOutside K L (S ∪ N.primeFactors))
    (hFW : fwDifferentBound K L (S ∪ N.primeFactors)) :
    Real.logb 2 (Module.finrank ℚ L : ℝ) +
      Real.logb 2 |(NumberField.discr L : ℝ)| / (Module.finrank ℚ L : ℝ) ≤
      ((2 * (k * (b + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) := by
  apply division_binary_cost L hm hc
  refine (division_bound_of_unramified K L S N b hN hd inferInstance hS hu hFW).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N)
    (Nat.cast_le.mpr hn) _) (divisionBoundConstant_pos K S).le

end Q484.JointCrystal
