import Mathlib

namespace Q484.Crystal

theorem trace_maximal_pair {L U : Type*} [Field L] [Field U] [Algebra L U]
    (R : Subalgebra L U) (u v : R)
    (hR : R = Algebra.adjoin L ({(u : U), (v : U)} : Set U))
    (g : R →ₐ[L] L) :
    RingHom.ker g = Ideal.span ({u - algebraMap L R (g u),
      v - algebraMap L R (g v)} : Set R) := by
  let I := Ideal.span ({u - algebraMap L R (g u), v - algebraMap L R (g v)} : Set R)
  let q := Ideal.Quotient.mkₐ L I
  have gen (z : R) (hz : z = u ∨ z = v) : q z = algebraMap L (R ⧸ I) (g z) := by
    rw [← q.commutes, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    rcases hz with rfl | rfl <;> simp
  apply le_antisymm
  · intro z hz
    have hmem : (z : U) ∈ Algebra.adjoin L ({(u : U), (v : U)} : Set U) := by
      rw [← hR]
      exact z.property
    have aux (t : U) (ht : t ∈ Algebra.adjoin L ({(u : U), (v : U)} : Set U)) :
        ∃ w : R, (w : U) = t ∧ q w = algebraMap L (R ⧸ I) (g w) := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ht
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with h | h
        · exact ⟨u, h.symm, gen u (Or.inl rfl)⟩
        · exact ⟨v, (Set.mem_singleton_iff.mp h).symm, gen v (Or.inr rfl)⟩
      · intro a
        exact ⟨algebraMap L R a, rfl, by simp⟩
      · rintro x y _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a+b, rfl, by rw [map_add q, ha, hb, map_add g, RingHom.map_add]⟩
      · rintro x y _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a*b, rfl, by rw [map_mul q, ha, hb, map_mul g, RingHom.map_mul]⟩
    obtain ⟨w, hw, eq⟩ := aux _ hmem
    have ew : w = z := Subtype.ext hw
    change g z = 0 at hz
    rw [ew, hz, map_zero] at eq
    exact Ideal.Quotient.eq_zero_iff_mem.mp eq
  · apply Ideal.span_le.mpr
    intro z hz
    change g z = 0
    rcases Set.mem_insert_iff.mp hz with h | h
    · simp [h]
    · simp [Set.mem_singleton_iff.mp h]

end Q484.Crystal
