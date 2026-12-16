import Mathlib

namespace Q484.Projection

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L] [Algebra K L]

abbrev ChartFraction (f : R →+* K) : Prop :=
  letI : Algebra R K := f.toAlgebra
  IsFractionRing R K

abbrev ChartIntegral (f : R →+* K) (x : L) : Prop :=
  ((algebraMap K L).comp f).IsIntegralElem x

theorem ChartIntegral.mul {f : R →+* K} {b x : L}
    (hb : ChartIntegral f b) (hx : ChartIntegral f x) : ChartIntegral f (b * x) := by
  letI : Algebra R L := ((algebraMap K L).comp f).toAlgebra
  exact (show IsIntegral R b from hb).mul (show IsIntegral R x from hx)

variable [IsIntegrallyClosed R] [FiniteDimensional K L]

theorem traceOnChart (f : R →+* K) (hf : ChartFraction f)
    (y : L) (hy : ChartIntegral f y) : ∃ p : R, f p = Algebra.trace K L y := by
  letI : Algebra R K := f.toAlgebra
  letI : Algebra R L := ((algebraMap K L).comp f).toAlgebra
  have : IsFractionRing R K := hf
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral R (Algebra.trace K L y) :=
    Algebra.isIntegral_trace (show IsIntegral R y from hy)
  exact IsIntegrallyClosed.isIntegral_iff.mp ht

theorem traceTwoCharts (f g : R →+* K) (hf : ChartFraction f) (hg : ChartFraction g)
    (a : K) (d : ℕ) (b x : L)
    (h : ChartIntegral f (b * x)) (h' : ChartIntegral g (a ^ d • (b * x))) :
    ∃ p q : R, f p = Algebra.trace K L (b * x) ∧ a ^ d * f p = g q := by
  obtain ⟨p, hp⟩ := traceOnChart f hf _ h
  obtain ⟨q, hq⟩ := traceOnChart g hg _ h'
  exact ⟨p, q, hp, by rw [hp, hq, map_smul, smul_eq_mul]⟩

theorem traceTwoCharts_mul (f g : R →+* K) (hf : ChartFraction f) (hg : ChartFraction g)
    (a : K) (m n : ℕ) (b x : L)
    (hb : ChartIntegral f b) (hx : ChartIntegral f x)
    (hb' : ChartIntegral g (a ^ m • b)) (hx' : ChartIntegral g (a ^ n • x)) :
    ∃ p q : R, f p = Algebra.trace K L (b * x) ∧ a ^ (m + n) * f p = g q := by
  refine traceTwoCharts f g hf hg a (m + n) b x (ChartIntegral.mul hb hx) ?_
  rw [pow_add, mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  exact ChartIntegral.mul hb' hx'

end Q484.Projection
