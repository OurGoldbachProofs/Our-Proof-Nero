import Mathlib

namespace Q484.Signed

open PowerSeries

variable {K : Type*} [Field K]

def sigmaEven (f : PowerSeries K) : Prop := ∀ n : ℕ, Odd n → coeff n f = 0

theorem sigma_even_derivative {f : PowerSeries K} (hf : sigmaEven f) :
    constantCoeff (PowerSeries.derivative f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
  simp [hf 1 (by decide)]

/-- The odd part commutes with multiplication by an even series.
This also works in characteristic two and for nonunit denominators. -/
theorem sigma_even_quotient {f g q : PowerSeries K}
    (hf : sigmaEven f) (hg : sigmaEven g) (hne : g ≠ 0) (he : q * g = f) :
    sigmaEven q := by
  classical
  let u : PowerSeries K := PowerSeries.mk fun n => if Odd n then coeff n q else 0
  have hz : u * g = 0 := by
    ext n
    rw [map_zero]
    have h : coeff n (u * g) = if Odd n then coeff n (q * g) else 0 := by
      rw [coeff_mul, coeff_mul]
      have hs (s : Finset (ℕ × ℕ)) (v : ℕ × ℕ → K) :
          (if Odd n then ∑ x ∈ s, v x else 0) = ∑ x ∈ s, if Odd n then v x else 0 := by
        by_cases hn : Odd n <;> simp [hn]
      rw [hs]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i,j⟩ hij
      have hn : i + j = n := by simpa using hij
      by_cases hj : Odd j
      · simp [hg j hj]
      have hp : Odd i ↔ Odd n := by
        rw [Nat.odd_iff, Nat.odd_iff]
        rw [Nat.odd_iff] at hj
        omega
      simp only [u, coeff_mk, hp, ite_mul, zero_mul]
    rw [h, he]
    split_ifs with hn
    · exact hf n hn
    · rfl
  have hu := (mul_eq_zero.mp hz).resolve_right hne
  intro n hn
  simpa [u, hn] using congrArg (coeff n) hu

end Q484.Signed


