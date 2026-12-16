import Q484.Crystal.TraceTransportDualEval

namespace Q484.Crystal
open TrivSqZeroExt

theorem trace_transport_split_span (R : Type*) [CommRing R] (p : ℕ) :
    splitIdeal (Ideal.span {(p:R)}) R =
      Ideal.span {(p : DualNumber R), DualNumber.eps} := by
  apply le_antisymm
  · intro x hx
    change x.fst ∈ Ideal.span {(p:R)} at hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
    have he : x = (p : DualNumber R) * inl a + DualNumber.eps * inl x.snd := by
      apply TrivSqZeroExt.ext
      · rw [fst_add, fst_mul, fst_mul, fst_natCast, fst_inl, DualNumber.fst_eps,
          zero_mul, add_zero]
        exact ha
      · simp only [snd_add, DualNumber.snd_mul, snd_natCast, snd_inl,
          DualNumber.fst_eps, DualNumber.snd_eps, fst_inl, mul_zero, zero_mul,
          one_mul, zero_add]
    rw [he]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    intro x hx
    change x.fst ∈ Ideal.span {(p:R)}
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [fst_natCast]
      exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff.mp hx, DualNumber.fst_eps]
      exact Ideal.zero_mem _

theorem trace_transport_dual_ideal (R S : Type*) [CommRing R] [CommRing S]
    [Algebra (DualNumber R) S] (p : ℕ) :
    (splitIdeal (Ideal.span {(p:R)}) R).map (algebraMap (DualNumber R) S) =
      (splitIdeal (Ideal.span {(p:S)}) S).map (traceTransportDualEval R S) := by
  simp only [trace_transport_split_span, Ideal.map_span, Set.image_insert_eq,
    Set.image_singleton, map_natCast, trace_dual_eval_eps]

end Q484.Crystal

