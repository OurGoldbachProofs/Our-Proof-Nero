import Q484.Criterion.SingleEmbedding

namespace Q484.Criterion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [Algebra L ℂ] {V ι : Type} {n : ℕ}

/-- The selected-embedding bound of boundedJet gives the original, undoubled
coefficient bound for each summand in naturalTotal. -/
theorem naturalWeight [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset V) (lift : V → (ι → Fin n) → F)
    (scale radius β γ : ℝ)
    (valid : ∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))) :
    ∀ k : ↥places × (ι → Fin n) × (F →ₐ[L] ℂ),
      ‖k.2.2 (lift k.1.val k.2.1)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2)) := by
  intro k
  exact valid k.1.val k.1.property k.2.1 (k.2.2.restrictScalars ℚ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairedProlongation_good k.2.2⟩)

end Q484.Criterion
