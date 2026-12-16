import Q484.Signed.IntegralQuotient
import Q484.Signed.Reciprocity

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/-- Integral form of the signed comparison. AC II (5.2) supplies only
the leading coefficient after the lower ones vanish. The association
and Sprung divisibility are used after both nonvanishing proofs. -/
theorem integral_signed_reciprocity {K L R : Type*} [Field K] [Field L]
    [Algebra K L] [CommRing R] [IsDomain R] (φ : R →+* L) (hφ : Function.Injective φ)
    (Y z roots f : Fin 2 → PowerSeries L) (col ξ : Fin 2 → PowerSeries R)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (hA : (A.map constantCoeff).det ≠ 0)
    {h g : PowerSeries R} {d : L} (hh : PowerSeries.map φ h ≠ 0)
    (hg : PowerSeries.map φ g ≠ 0) (hd : d ≠ 0)
    (arith : ∀ j, Y j * PowerSeries.map φ h = z j * PowerSeries.map φ g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    (coleman : ∀ i, PowerSeries.map φ (col i) = C d * f i)
    (a : Fin 2 → L) {r : ℕ} (hr : 0 < r) (ha : ∀ i, a i ≠ 0)
    (ht : Transcendental K (a 0 / a 1))
    (low : ∀ k < r, signedRowCoeff k Y = 0)
    (leading : signedRowCoeff r Y = a ᵥ* A.map constantCoeff)
    (hchar : ∀ i, f i ≠ 0 → Associated (col i * g) (ξ i * h))
    (sprung : f 0 ≠ 0 → ∃ c : L, c ≠ 0 ∧ PowerSeries.map φ (ξ 0) ∣ C c * f 0) :
    (∀ i, (ξ i).order = r ∧ ∃ u : Rˣ, coeff r (PowerSeries.map φ (ξ i)) = a i * φ (u : R)) ∧
    (∃ m : ℕ, r ≤ m ∧ (∀ i, (f i).order = m) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1))) ∧
      AlgebraicIndependent K f := by
  obtain ⟨v, hv, cross⟩ := signed_regular_decomposition hh hA
    (signed_root_reciprocity arith recip decomp)
  have hu : IsUnit (A.map constantCoeff) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  rw [hv] at low leading
  obtain ⟨hv0,hc⟩ := (signed_vector_comparison v A hu r a).mpr ⟨low,leading⟩
  have he (i : Fin 2) : coeff r (v i) = a i := congrFun hc i
  have ho (i : Fin 2) : (v i).order = r :=
    PowerSeries.order_eq_nat.mpr ⟨by rw [he]; exact ha i, fun k hk => congrFun (hv0 k hk) i⟩
  have hn (i : Fin 2) : f i ≠ 0 := by
    intro hz
    have hvi : v i ≠ 0 := by
      intro hzero
      exact ha i (by rw [← he, hzero, map_zero])
    exact mul_ne_zero hvi hh (by rw [cross i, hz, zero_mul])
  have eq (i : Fin 2) : v i * PowerSeries.map φ h = PowerSeries.map φ (col i * g) := by
    rw [cross, map_mul, coleman]
    ring
  have hξ (i : Fin 2) := (integral_quotient_of_characteristic φ hφ hh
    (hchar i (hn i)) (eq i) (ho i)).2
  refine ⟨fun i => by rw [← he i]; exact hξ i, ?_⟩
  obtain ⟨c,hc0,hdiv⟩ := sprung (hn 0)
  have hr0 : (PowerSeries.map φ (ξ 0)).order = r := by
    obtain ⟨h₁,h₂⟩ := PowerSeries.order_eq_nat.mp (hξ 0).1
    refine PowerSeries.order_eq_nat.mpr ⟨?_, ?_⟩
    · rw [PowerSeries.coeff_map]
      exact fun e => h₁ (hφ (e.trans (map_zero _).symm))
    · intro k hk
      rw [PowerSeries.coeff_map, h₂ k hk, map_zero]
  have hC : (C d : PowerSeries L) ≠ 0 := by
    intro e
    exact hd (by simpa using congrArg (constantCoeff (R := L)) e)
  apply signed_analytic_conclusion f hr hh (mul_ne_zero hC hg) (cross 0) (cross 1)
    (ho 0) (ho 1) hc0 hdiv hr0
  rwa [he,he]

end Q484.Signed
