import Q473Plus.Exact.WeightUniformOperator
namespace Q473Plus.Exact.Words
theorem weight_embedding (p n : ℕ) [Fact p.Prime] :
    Topology.IsEmbedding (Units.map (weightOperator p n).toMonoidHom) := by
  letI : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  have c : Continuous (Units.map (weightOperator p n).toMonoidHom) := by
    apply Units.continuous_iff.mpr
    exact ⟨(weightOperator_continuous p n).comp Units.continuous_val,
      (weightOperator_continuous p n).comp (Units.continuous_val.comp continuous_inv)⟩
  apply (c.isClosedEmbedding _).isEmbedding
  intro u v h
  exact Units.ext (weightOperator_injective p n (congrArg Units.val h))
end Q473Plus.Exact.Words
