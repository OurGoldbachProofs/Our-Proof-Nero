import Q484.Signed.Analytic
import Q484.Signed.Vector

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/- AC II (5.2) is used only in the lowest degree. Input v consists of
the signed fractions after regularity at X=0 has been established.
The hypothesis for divisibility is needed only after nonvanishing. -/
theorem signed_leading_comparison {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v f : Fin 2 → PowerSeries L) (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : IsUnit (A.map constantCoeff)) (a : Fin 2 → L)
    {r : ℕ} (hr : 0 < r) (ha : ∀ i, a i ≠ 0)
    (ht : Transcendental K (a 0 / a 1))
    (low : ∀ k < r, signedRowCoeff k (v ᵥ* A) = 0)
    (leading : signedRowCoeff r (v ᵥ* A) = a ᵥ* A.map constantCoeff)
    {h d : PowerSeries L} (hh : h ≠ 0) (hd : d ≠ 0)
    (cross : ∀ i, v i * h = f i * d)
    (ideal : (∀ i, f i ≠ 0) → ∃ (ξ : PowerSeries L) (c : L),
      c ≠ 0 ∧ ξ ∣ C c * f 0 ∧ ξ.order = r) :
    (∀ i, (v i).order = r) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  obtain ⟨hv, hc⟩ := (signed_vector_comparison v A hA r a).mpr ⟨low, leading⟩
  have he (i : Fin 2) : coeff r (v i) = a i := congrFun hc i
  have ho (i : Fin 2) : (v i).order = r := by
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨by rw [he]; exact ha i, fun k hk => congrFun (hv k hk) i⟩
  have hn (i : Fin 2) : f i ≠ 0 := by
    intro hz
    have hvi : v i ≠ 0 := by
      intro hzero
      exact ha i (by rw [← he, hzero, map_zero])
    exact mul_ne_zero hvi hh (by rw [cross i, hz, zero_mul])
  obtain ⟨ξ, c, hne, hdiv, hξ⟩ := ideal hn
  refine ⟨ho, signed_analytic_conclusion f hr hh hd (cross 0) (cross 1)
    (ho 0) (ho 1) hne hdiv hξ ?_⟩
  rwa [he, he]

end Q484.Signed
