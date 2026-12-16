import Mathlib

namespace Q484.Crystal

open MvPolynomial

/-- Clearing a common quadratic denominator commutes with evaluation in an
extension field, even when the denominator specializes to zero. -/
theorem homogeneousReading {σ ι F K : Type*} [Field F] [Field K] [Algebra F K]
    (D : MvPolynomial σ F) (A : ι → MvPolynomial σ F)
    (hD : D.IsHomogeneous 2) (hA : ∀ i, (A i).IsHomogeneous 2)
    (p : MvPolynomial ι F) :
    ∃ (k : ℕ) (q : MvPolynomial σ F), q.IsHomogeneous (2 * k) ∧
      ∀ (v : σ → K) (m : ι → K), (∀ i, aeval v (A i) = aeval v D * m i) →
        aeval v q = (aeval v D)^k * aeval m p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, C c, ?_, fun v m _ => by simp⟩
    simpa using (hD.pow 0).C_mul c
  | add p r hp hr =>
    obtain ⟨k, q, hq, eq⟩ := hp
    obtain ⟨j, s, hs, es⟩ := hr
    refine ⟨k + j, q * D ^ j + D ^ k * s, ?_, fun v m hm => ?_⟩
    · rw [Nat.mul_add]
      exact (hq.mul (hD.pow j)).add ((hD.pow k).mul hs)
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, eq v m hm,
        es v m hm, map_add, pow_add]
      ring
  | mul_X p i hp =>
    obtain ⟨k, q, hq, eq⟩ := hp
    refine ⟨k + 1, q * A i, ?_, fun v m hm => ?_⟩
    · rw [Nat.mul_add, Nat.mul_one]
      exact hq.mul (hA i)
    · rw [map_mul, eq v m hm, hm i, map_mul, aeval_X, pow_succ]
      ring

end Q484.Crystal
