import Q484.Height.PairGrid

namespace Q484.Signed
open Q484.Height Q484.Crystal

variable {I K F : Type} [LinearOrder I] [Field K] [Field F] [Algebra F K]

theorem cm_pair_fill (q t : I → K) (g : PairIndex I → K) (a b : F) (ha : a ≠ 0) :
    ∃ J : Sym2 I → K,
      (∀ p : PairIndex I, algebraMap F K (a^2) * J (pairIndexEquiv I p) =
        g p - t p.val.1 * (algebraMap F K a * q p.val.2) -
        algebraMap F K b * (algebraMap F K a * q p.val.1) * (algebraMap F K a * q p.val.2)) ∧
      ∀ (i j : I) (h : K), J s(i,j) = h ↔
        let p := (pairIndexEquiv I).symm s(i,j)
        algebraMap F K (a^2) * h =
          g p - t p.val.1 * (algebraMap F K a * q p.val.2) -
          algebraMap F K b * (algebraMap F K a * q p.val.1) * (algebraMap F K a * q p.val.2) := by
  have hn : algebraMap F K (a^2) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F K).injective).mpr (pow_ne_zero _ ha)
  let rhs := fun p : PairIndex I =>
    g p - t p.val.1 * (algebraMap F K a * q p.val.2) -
    algebraMap F K b * (algebraMap F K a * q p.val.1) * (algebraMap F K a * q p.val.2)
  refine ⟨fun z => rhs ((pairIndexEquiv I).symm z) / algebraMap F K (a^2), ?_, ?_⟩
  · intro p
    change algebraMap F K (a^2) *
      (rhs ((pairIndexEquiv I).symm (pairIndexEquiv I p)) / algebraMap F K (a^2)) = rhs p
    rw [Equiv.symm_apply_apply, mul_comm, div_mul_cancel₀ _ hn]
  · intro i j h
    change rhs ((pairIndexEquiv I).symm s(i,j)) / algebraMap F K (a^2) = h ↔
      algebraMap F K (a^2) * h = rhs ((pairIndexEquiv I).symm s(i,j))
    rw [div_eq_iff hn, mul_comm h, eq_comm]

end Q484.Signed
