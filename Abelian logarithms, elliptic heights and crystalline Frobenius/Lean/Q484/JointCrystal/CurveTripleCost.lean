import Q484.JointCrystal.CurveTripleUnramified
import Q484.JointCrystal.CurveFieldBudget
namespace Q484.JointCrystal
open Q484.Division Q484.Quant

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  {G A B : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
  [DistribMulAction (L ≃ₐ[K] L) G] [DistribMulAction (L ≃ₐ[K] L) A]
  [DistribMulAction (L ≃ₐ[K] L) B]
  (M : IntermediateField K L) [NumberField M] [IsGalois K M] [FiniteDimensional K M]
  {N : ℕ} {S : Finset ℕ}

theorem curve_triple_cost [IsScalarTower ℚ K M] (Q : G)
    (fixed : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (ker : M.fixingSubgroup = divStabilizer K L N Q ⊓
      divStabilizer K L N (0 : A) ⊓ divStabilizer K L N (0 : B))
    (hN : 0 < N)
    (mixed : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N Q) →
      unramifiedOutside K D (S ∪ N.primeFactors))
    (first : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N (0 : A)) →
      unramifiedOutside K D (S ∪ N.primeFactors))
    (second : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N (0 : B)) →
      unramifiedOutside K D (S ∪ N.primeFactors))
    (hS : ∀ q ∈ S, Nat.Prime q)
    {m k b : ℕ} (hm : 0 < m) (hc : divisionBoundConstant K S ≤ (m : ℝ))
    (hn : N ≤ m ^ k) (hd : Module.finrank K M ≤ N ^ b)
    (hFW : fwDifferentBound K M (S ∪ N.primeFactors)) :
    Real.logb 2 (Module.finrank ℚ M : ℝ) +
      Real.logb 2 |(NumberField.discr M : ℝ)| / (Module.finrank ℚ M : ℝ) ≤
      ((2 * (k * (b + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) :=
  curve_field_budget S hS hN hm hc hn hd
    (curve_triple_unramified M Q fixed ker hN mixed first second) hFW

end Q484.JointCrystal
