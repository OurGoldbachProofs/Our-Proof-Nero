import Mathlib

namespace Q484.Criterion

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Lines 1257–1259. The reduced space may have dimension smaller
than the dimension d of the original rational space. -/
theorem codimension_after_sum (S W : Submodule K V) (w d : ℕ)
    (hS : w ≤ finrank K (V ⧸ S)) (hW : finrank K W ≤ d) :
    w - d ≤ finrank K (V ⧸ (S ⊔ W)) := by
  have h₁ := S.finrank_quotient_add_finrank
  have h₂ := (S ⊔ W).finrank_quotient_add_finrank
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq S W
  omega

/-- Line 1260, one prime. The index is the number of cosets. -/
theorem index_after_sum [Finite K] (S W : Submodule K V) (w d : ℕ)
    (hS : w ≤ finrank K (V ⧸ S)) (hW : finrank K W ≤ d) :
    Nat.card K ^ (w - d) ≤ Nat.card (V ⧸ (S ⊔ W)) := by
  classical
  letI := Fintype.ofFinite K
  have e := (Module.finBasis K (V ⧸ (S ⊔ W))).equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_right (Fintype.card_pos) (codimension_after_sum S W w d hS hW)

end Q484.Criterion
