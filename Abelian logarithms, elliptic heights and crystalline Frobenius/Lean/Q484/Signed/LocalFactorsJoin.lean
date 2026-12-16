import Q484.Signed.LocalBlocks
import Q484.Signed.LocalFactors

namespace Q484.Signed

theorem localFactors_zero (K : Type*) [Field K] {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (hi : Function.Injective ((LinearMap.range (localFactorX K e)).mkQ.comp
      (LinearMap.ker (localFactorX K e)).subtype)) :
    localFactorX K e = 0 ∧ ∀ i, e i ≤ 1 := by
  classical
  have hz := signed_nilpotent_zero _ (localFactorX_nilpotent K e) hi
  refine ⟨hz, signed_blocks_le_one e (localFactorBasis K e) _ hz ?_⟩
  intro i j hj
  exact localFactorX_basis K e i ⟨j, by omega⟩ hj

end Q484.Signed
