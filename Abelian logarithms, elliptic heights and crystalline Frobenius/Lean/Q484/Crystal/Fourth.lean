import Mathlib

namespace Q484.Crystal

open Polynomial

/-- Restoring the last diagonal coordinate by the trace relation. -/
theorem fourth_kernel {R K : Type*} [CommRing R] [CommRing K]
    (i : R →+* K) (f a : R) (h : RingHom.ker i = Ideal.span {f}) :
    RingHom.ker (eval₂RingHom i (i a)) = Ideal.span {C f, X - C a} := by
  have hev (p : R[X]) : eval₂RingHom i (i a) p = i (eval a p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, eval_add, map_add]
    | monomial n r => simp [← C_mul_X_pow_eq_monomial]
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker, hev] at hp
    have ha : eval a p ∈ RingHom.ker i := hp
    rw [h, Ideal.mem_span_singleton] at ha
    have hc : C (eval a p) ∈ Ideal.span {C f, X - C a} := by
      obtain ⟨r, hr⟩ := ha
      rw [hr, map_mul, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have hd : p - C (eval a p) ∈ Ideal.span {C f, X - C a} := by
      have hdvd : X - C a ∣ p - C (eval a p) := by
        apply Polynomial.dvd_iff_isRoot.mpr
        simp [Polynomial.IsRoot]
      obtain ⟨g, hg⟩ := hdvd
      rw [hg, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    simpa using Ideal.add_mem _ hd hc
  · apply Ideal.span_le.mpr
    intro p hp
    change p ∈ RingHom.ker (eval₂RingHom i (i a))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · rw [RingHom.mem_ker, hev, eval_C, ← RingHom.mem_ker, h]
      exact Ideal.subset_span (by simp)
    · rw [RingHom.mem_ker, hev]
      simp

end Q484.Crystal
