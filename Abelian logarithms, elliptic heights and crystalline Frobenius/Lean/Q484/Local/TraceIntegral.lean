import Mathlib

namespace Q484.Local

variable {K : Type*} [Field K] [NumberField K]

/-- Entrywise arithmetic trace step in §13 and lines 1078–1086.
The finite-place estimates must establish global integrality after division. -/
theorem trace_two_pow_integral (q : ℕ) {x r : K}
    (hx : x = 2 ^ q * r) (hr : IsIntegral ℤ r) :
    ∃ n : ℤ, (Algebra.trace ℚ K x : ℝ) = 2 ^ q * (n : ℝ) := by
  have ht : IsIntegral ℤ (Algebra.trace ℚ K r) := Algebra.isIntegral_trace hr
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  have he : x = ((2 : ℚ) ^ q) • r := by
    rw [hx, Algebra.smul_def, map_pow, map_ofNat]
  refine ⟨n, ?_⟩
  rw [he, map_smul, smul_eq_mul, ← hn]
  simp

/-- Global principal ideal formulation for a single entry. -/
theorem trace_of_principal_membership (q : ℕ) (x : NumberField.RingOfIntegers K)
    (hx : x ∈ Ideal.span ({2 ^ q} : Set (NumberField.RingOfIntegers K))) :
    ∃ n : ℤ, (Algebra.trace ℚ K (algebraMap (NumberField.RingOfIntegers K) K x) : ℝ) =
      2 ^ q * (n : ℝ) := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
  apply trace_two_pow_integral q (r := algebraMap (NumberField.RingOfIntegers K) K r)
  · rw [hr, map_mul, map_pow, map_ofNat]
  · exact (IsIntegralClosure.isIntegral ℤ K r).algebraMap

/-- Membership in a principal fractional module can be tested after
localization at every maximal ideal. We express each local membership
by clearing a denominator outside that ideal. -/
theorem principal_local_global {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (x a : A)
    (h : ∀ M : Ideal R, M.IsMaximal →
      ∃ s : R, s ∉ M ∧ ∃ y : R, algebraMap R A s * x = a * algebraMap R A y) :
    ∃ y : R, x = a * algebraMap R A y := by
  let D : Ideal R :=
    { carrier := {s | ∃ y : R, algebraMap R A s * x = a * algebraMap R A y}
      zero_mem' := by exact ⟨0, by simp⟩
      add_mem' := by
        intro s t hs ht
        obtain ⟨y, hy⟩ := hs
        obtain ⟨z, hz⟩ := ht
        refine ⟨y + z, ?_⟩
        rw [map_add, add_mul, hy, hz, map_add, mul_add]
      smul_mem' := by
        intro b s hs
        obtain ⟨y, hy⟩ := hs
        refine ⟨b * y, ?_⟩
        rw [smul_eq_mul, map_mul, mul_assoc, hy, map_mul, mul_left_comm] }
  have htop : D = ⊤ := by
    by_contra hn
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal D hn
    obtain ⟨s, hs, hy⟩ := h M hm
    exact hs (hle (show s ∈ D from hy))
  have h1 : (1 : R) ∈ D := by rw [htop]; trivial
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, by simpa using hy⟩

/-- §13. The entry may initially be any field element. -/
theorem trace_of_local_membership (q : ℕ) (x : K)
    (h : ∀ M : Ideal (NumberField.RingOfIntegers K), M.IsMaximal →
      ∃ s : NumberField.RingOfIntegers K, s ∉ M ∧
        ∃ y : NumberField.RingOfIntegers K,
          algebraMap (NumberField.RingOfIntegers K) K s * x =
            2 ^ q * algebraMap (NumberField.RingOfIntegers K) K y) :
    ∃ n : ℤ, (Algebra.trace ℚ K x : ℝ) = 2 ^ q * (n : ℝ) := by
  obtain ⟨y, hy⟩ := principal_local_global (R := NumberField.RingOfIntegers K) x (2 ^ q) h
  exact trace_two_pow_integral q hy (IsIntegralClosure.isIntegral ℤ K y).algebraMap

end Q484.Local
