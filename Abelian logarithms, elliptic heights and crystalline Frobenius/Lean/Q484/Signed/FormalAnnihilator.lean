import Q484.Signed.SelmerTrace

namespace Q484.Signed

/-- The finite reduction group is killed by its order. This order is a unit on
the target of the integral Tate pairing. -/
theorem formal_annihilator {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    {V L D : Type*} [AddCommGroup V] [AddCommGroup L] [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (hex : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (f : L →+ ℤ_[p]) (hf : ∀ v, f (inc v) = 0) (x : L) : f x = 0 := by
  obtain ⟨v,hv⟩ := (hex (Fintype.card D • x)).mp (by
    rw [map_nsmul]
    exact card_nsmul_eq_zero)
  have h := hf v
  rw [hv, map_nsmul, nsmul_eq_mul] at h
  have hc : (Fintype.card D : ℤ_[p]) = p + 1 - (a : ℤ_[p]) := by
    simpa using congrArg (fun n : ℤ => (n : ℤ_[p])) hcard
  rw [hc] at h
  exact (mul_eq_zero.mp h).resolve_left (signedUnits hp a ha).2.2.ne_zero

end Q484.Signed


