import Mathlib

namespace Q484.Signed
open PowerSeries

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (φ : ℤ_[p] →+* L)
    (hφ : Function.Injective φ)

include hφ in
theorem signed_clearing_ne (e : ℕ) : φ ((p : ℤ_[p]) ^ e) ≠ 0 :=
  (map_ne_zero_iff φ hφ).mpr (pow_ne_zero e (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

include hφ in
theorem signed_divisibility_of_ideal (ξ : PowerSeries ℤ_[p]) (f : PowerSeries L)
    (h : ∃ (n : ℕ) (g : PowerSeries ℤ_[p]),
      PowerSeries.map φ g = C (φ ((p : ℤ_[p]) ^ n)) * f ∧
      Ideal.span {g} ≤ Ideal.span {ξ}) :
    ∃ c : L, c ≠ 0 ∧ PowerSeries.map φ ξ ∣ C c * f := by
  obtain ⟨n,g,he,hi⟩ := h
  refine ⟨_, signed_clearing_ne φ hφ n, ?_⟩
  rw [← he]
  exact map_dvd _ (Ideal.mem_span_singleton.mp (hi (Ideal.subset_span (Set.mem_singleton _))))

end Q484.Signed
