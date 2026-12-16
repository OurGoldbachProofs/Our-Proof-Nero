import Q484.Curve.LocalApprox

namespace Q484.Curve
open IsLocalRing

private theorem henselOfComplete (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R where
  is_henselian f hf a ha hd := by
    exact HenselianRing.is_henselian (I := maximalIdeal R) f hf a ha
      (hd.map (Ideal.Quotient.mk _))

open scoped Pointwise in
private theorem compactComplete (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] : IsAdicComplete (maximalIdeal R) R where
  prec' f hf := by
    let S (n : ℕ) : Set R := f n +ᵥ (((maximalIdeal R)^n : Ideal R) : Set R)
    have dec (n : ℕ) : S (n+1) ⊆ S n := by
      apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
      simpa [S] using (hf n.le_succ).symm
    have closed (n : ℕ) : IsClosed (S n) :=
      (IsNoetherianRing.isClosed_ideal ((maximalIdeal R)^n)).vadd (f n)
    obtain ⟨x,hx⟩ := (closed 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S dec (by simp [S]) closed
    refine ⟨x, fun n => ?_⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_iInter.mp hx n
    simpa [SModEq.sub_mem] using hy

instance descentLocalCompact : CompactSpace DescentLocalIntegers := by
  have hf : Finite (ResidueField DescentLocalIntegers) := by
    unfold ResidueField
    rw [← IsLocalRing.ker_eq_maximalIdeal localReduction localReductionSurjective]
    exact Finite.of_injective _
      (RingHom.quotientKerEquivOfSurjective localReductionSurjective).injective
  apply (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := DescentCompletion)).mpr
  refine ⟨?_, inferInstanceAs (IsDiscreteValuationRing DescentLocalIntegers), hf⟩
  let H : OpenAddSubgroup DescentCompletion :=
    ⟨(Valued.integer DescentCompletion).toAddSubgroup,
      Valued.isOpen_valuationSubring DescentCompletion⟩
  exact H.isClosed.isComplete.completeSpace_coe

instance descentLocalHenselian : HenselianLocalRing DescentLocalIntegers := by
  let _ := compactComplete DescentLocalIntegers
  exact henselOfComplete DescentLocalIntegers

end Q484.Curve
