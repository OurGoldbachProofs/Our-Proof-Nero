import Q484.Signed.Leading
import Q484.Signed.Characteristic

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/- §8, lines 3581–3639. The quotient sequence gives hchar after taking
characteristic ideals. The divisibility input is Sprung Thm 7.16.
Both are requested only for nonzero analytic functions. -/
theorem signed_comparison {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v f ξ : Fin 2 → PowerSeries L) (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : IsUnit (A.map constantCoeff)) (a : Fin 2 → L)
    {r : ℕ} (hr : 0 < r) (ha : ∀ i, a i ≠ 0)
    (ht : Transcendental K (a 0 / a 1))
    (low : ∀ k < r, signedRowCoeff k (v ᵥ* A) = 0)
    (leading : signedRowCoeff r (v ᵥ* A) = a ᵥ* A.map constantCoeff)
    {h d : PowerSeries L} (hh : h ≠ 0) (hd : d ≠ 0)
    (cross : ∀ i, v i * h = f i * d)
    (hchar : ∀ i, f i ≠ 0 → Associated (f i * d) (ξ i * h))
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ ξ 0 ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ u : Lˣ, coeff r (ξ i) = a i * ↑u) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  obtain ⟨hv, hc⟩ := (signed_vector_comparison v A hA r a).mpr ⟨low, leading⟩
  have he (i : Fin 2) : coeff r (v i) = a i := congrFun hc i
  have ho (i : Fin 2) : (v i).order = r :=
    PowerSeries.order_eq_nat.mpr ⟨by rw [he]; exact ha i, fun k hk => congrFun (hv k hk) i⟩
  have hn (i : Fin 2) : f i ≠ 0 := by
    intro hz
    have hvi : v i ≠ 0 := by
      intro hzero
      exact ha i (by rw [← he, hzero, map_zero])
    exact mul_ne_zero hvi hh (by rw [cross i, hz, zero_mul])
  have hξ (i : Fin 2) := characteristic_transfer hh (hchar i (hn i)) (cross i) (ho i)
  obtain ⟨c, hc0, hdiv⟩ := sprung (hn 0)
  constructor
  · intro i
    rw [← he i]
    exact hξ i
  · apply signed_analytic_conclusion f hr hh hd (cross 0) (cross 1)
      (ho 0) (ho 1) hc0 hdiv (hξ 0).1
    rwa [he, he]

end Q484.Signed
