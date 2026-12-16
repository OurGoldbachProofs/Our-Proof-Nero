import Mathlib

namespace Q484.Height

-- Lines 2368–2373. Enlarge the base field by the logarithms.
theorem independent_over_logField {K L ι κ : Type*} [Field K] [Field L] [Algebra K L]
    {q : ι → L} {h : κ → L} (hi : AlgebraicIndependent K (Sum.elim q h)) :
    AlgebraicIndependent (IntermediateField.adjoin K (Set.range q)) h := by
  have hs : AlgebraicIndependent K (Sum.elim h q) := by
    have he : Sum.elim h q = Sum.elim q h ∘ (Equiv.sumComm κ ι) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact hi.comp _ (Equiv.sumComm κ ι).injective
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hs).2

end Q484.Height
