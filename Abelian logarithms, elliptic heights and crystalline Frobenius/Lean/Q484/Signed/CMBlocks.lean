import Q484.Signed.CMRelations
import Q484.Signed.Rename

namespace Q484.Signed
open MvPolynomial
universe u

/-- §8. Two irreducible relations in disjoint blocks can be tested by
combining the two specializations into one assignment on the sum. -/
theorem cm_blocks_exclusion {α β F : Type*} {K L : Type u}
    [Finite α] [Finite β] [Nonempty α] [Nonempty β]
    [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {x : α ⊕ β → L} (hx : AlgebraicIndependent F x)
    (hk : Algebra.trdeg F K ≤ 1) {p : MvPolynomial α K} {q : MvPolynomial β K}
    (hp : Irreducible p) (hq : Irreducible q)
    (hpx : aeval (x ∘ Sum.inl) p = 0) (hqx : aeval (x ∘ Sum.inr) q = 0)
    (y : α → K) (z : β → K) (hpy : aeval y p = 0) (hqz : aeval z q ≠ 0) :
    False := by
  let l : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  let r : β ↪ α ⊕ β := ⟨Sum.inr, Sum.inr_injective⟩
  refine cm_relations_exclusion hx hk (irreducible_rename_of_embedding l hp)
    (irreducible_rename_of_embedding r hq) ?_ ?_ (Sum.elim y z) ?_ ?_
  · rw [aeval_rename]
    exact hpx
  · rw [aeval_rename]
    exact hqx
  · rw [aeval_rename]
    exact hpy
  · rw [aeval_rename]
    exact hqz

end Q484.Signed
