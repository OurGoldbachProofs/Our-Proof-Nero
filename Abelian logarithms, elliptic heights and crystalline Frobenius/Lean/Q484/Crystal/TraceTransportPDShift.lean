import Mathlib

namespace Q484.Crystal

variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R}

theorem trace_transport_pd_choose (h : DividedPowers I) (c : R) (hc : c ∈ I)
    (N j : ℕ) : c^j * (N.choose j : R) = (N.descFactorial j : R) * h.dpow j c := by
  rw [← h.factorial_mul_dpow_eq_pow hc, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_right_comm]

/-- Translation by a divided-power element preserves the truncating power
even when the target has no chosen divided powers. -/
theorem trace_transport_pd_shift_map (h : DividedPowers I) (c : R) (hc : c ∈ I)
    (i : R →+* S) (N : ℕ) (hN : (N : S) = 0) (s : S) :
    (s + i c)^N = s^N := by
  rw [add_comm, add_pow, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hd : (N.descFactorial j : S) = 0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      cases N with
      | zero => rw [Nat.zero_descFactorial_succ, Nat.cast_zero]
      | succ n => rw [Nat.succ_descFactorial_succ, Nat.cast_mul, hN, zero_mul]
    have hz : (i c)^j * (N.choose j : S) = 0 := by
      simpa only [map_mul, map_pow, map_natCast, hd, zero_mul] using
        congrArg i (trace_transport_pd_choose h c hc N j)
    rw [mul_right_comm, hz, zero_mul]
  · simp

theorem trace_transport_pd_shift_pow (h : DividedPowers I) (c : R) (hc : c ∈ I)
    (N : ℕ) (hN : (N : R) = 0) (s : R) : (s+c)^N = s^N :=
  trace_transport_pd_shift_map h c hc (RingHom.id R) N hN s

theorem trace_transport_pd_shift (h : DividedPowers I) (c : R) (hc : c ∈ I)
    (N : ℕ) (hN : (N : R) = 0) (s : R) (hs : s^N = 0) : (s+c)^N = 0 :=
  (trace_transport_pd_shift_pow h c hc N hN s).trans hs

end Q484.Crystal
