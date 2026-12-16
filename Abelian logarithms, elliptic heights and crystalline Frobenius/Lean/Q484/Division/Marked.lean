import Q484.Division.Stabilizer
import Q484.Division.Fixed

namespace Q484.Division

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
  {G : Type} [AddCommGroup G] [DistribMulAction (Ω ≃ₐ[K] Ω) G]

/-- Pointwise stabilizer of the full division fiber above the marked point. -/
def markedStabilizer (N : ℕ) (Q : G) : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {σ | ∀ x : G, N • x = N • Q → σ • x = x}
  one_mem' := fun x _ => one_smul _ x
  mul_mem' := by
    intro σ τ h k x hx
    rw [mul_smul, k x hx, h x hx]
  inv_mem' := by
    intro σ h x hx
    exact inv_smul_eq_iff.mpr (h x hx).symm

variable {K Ω} {N : ℕ} {Q : G} {σ : Ω ≃ₐ[K] Ω}

theorem mem_markedStabilizer : σ ∈ markedStabilizer K Ω N Q ↔
    ∀ x : G, N • x = N • Q → σ • x = x := Iff.rfl

theorem markedStabilizer_normal (hinv : ∀ τ : Ω ≃ₐ[K] Ω, τ • (N • Q) = N • Q) :
    (markedStabilizer K Ω N Q).Normal := by
  constructor
  intro σ h τ
  refine mem_markedStabilizer.mpr ?_
  intro x hx
  have ht : N • (τ⁻¹ • x) = N • Q := by rw [smul_comm N τ⁻¹, hx, hinv]
  rw [mul_smul, mul_smul, (mem_markedStabilizer.mp h) _ ht, smul_inv_smul]

theorem divStabilizer_le_markedStabilizer :
    divStabilizer K Ω N Q ≤ markedStabilizer K Ω N Q := by
  intro σ h
  exact mem_markedStabilizer.mpr fun _ hx => divStabilizer_fiber h hx

theorem markedField_le_divisionField :
    IntermediateField.fixedField (markedStabilizer K Ω N Q) ≤
      IntermediateField.fixedField (divStabilizer K Ω N Q) := by
  intro z hz
  exact (IntermediateField.mem_fixedField_iff _ z).mpr fun σ hσ =>
    (IntermediateField.mem_fixedField_iff (markedStabilizer K Ω N Q) z).mp hz σ
      (divStabilizer_le_markedStabilizer hσ)

theorem markedField_of_closed_division [IsGalois K Ω]
    [FiniteDimensional K (IntermediateField.fixedField (divStabilizer K Ω N Q))]
    (hinv : ∀ τ : Ω ≃ₐ[K] Ω, τ • (N • Q) = N • Q)
    (hc : (IntermediateField.fixedField (divStabilizer K Ω N Q)).fixingSubgroup =
      divStabilizer K Ω N Q) :
    FiniteDimensional K (IntermediateField.fixedField (markedStabilizer K Ω N Q)) ∧
    Normal K (IntermediateField.fixedField (markedStabilizer K Ω N Q)) ∧
    (IntermediateField.fixedField (markedStabilizer K Ω N Q)).fixingSubgroup =
      markedStabilizer K Ω N Q := by
  letI := markedStabilizer_normal hinv
  apply fixedField_of_contains (markedStabilizer K Ω N Q)
    (IntermediateField.fixedField (divStabilizer K Ω N Q))
  rw [hc]
  exact divStabilizer_le_markedStabilizer

end Q484.Division
