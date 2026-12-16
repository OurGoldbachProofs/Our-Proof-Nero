import Q473Plus.Effect.ProductThreshold
namespace Q473Plus.Effect
open NumberField Height
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

def traceDiscriminant (M : Fin r → Matrix (Fin r) (Fin r) ℤ) : ℕ :=
  (Matrix.of fun i j => (M i * M j).trace).det.natAbs

theorem traceDiscriminant_eq (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i, M i = Algebra.leftMulMatrix b (b i)) :
    traceDiscriminant M = (NumberField.discr K).natAbs := by
  rw [traceDiscriminant,← NumberField.discr_eq_discr K b,Algebra.discr_def]
  congr 2
  ext i j
  rw [Matrix.of_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,
    Algebra.trace_eq_matrix_trace b,map_mul,h,h]

theorem weight_basis (b : Module.Basis (Fin r) ℤ (𝓞 K)) :
    totalWeight K = r := by
  rw [NumberField.totalWeight_eq_finrank,← NumberField.RingOfIntegers.rank,
    Module.finrank_eq_card_basis b,Fintype.card_fin]
end Q473Plus.Effect
