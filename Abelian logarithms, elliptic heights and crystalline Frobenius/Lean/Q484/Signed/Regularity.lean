import Mathlib

namespace Q484.Signed

open PowerSeries Matrix

variable {K : Type*} [Field K]

/-- §8, lines 3551–3583. The determinant of the logarithm matrix
is a unit at zero, so its inverse takes the arithmetic row back to
power series. The cleared identities identify those series with
the original fractions. -/
theorem signed_regular_decomposition
    {A : Matrix (Fin 2) (Fin 2) (PowerSeries K)}
    {Y f : Fin 2 → PowerSeries K} {h t : PowerSeries K}
    (hh : h ≠ 0) (hA : (A.map constantCoeff).det ≠ 0)
    (he : ∀ j, Y j * h = (f ᵥ* A) j * t) :
    ∃ F : Fin 2 → PowerSeries K, Y = F ᵥ* A ∧ ∀ i, F i * h = f i * t := by
  have hu : IsUnit A.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simpa only [Matrix.det_fin_two, map_sub, map_mul, Matrix.map_apply] using hA
  refine ⟨Y ᵥ* A⁻¹, ?_, ?_⟩
  · rw [vecMul_vecMul, Matrix.nonsing_inv_mul A hu, vecMul_one]
  · have eq : h • Y = t • (f ᵥ* A) := by
      ext i : 1
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using he i
    have aux := congrArg (fun v => v ᵥ* A⁻¹) eq
    simp only [smul_vecMul, vecMul_vecMul, Matrix.mul_nonsing_inv A hu,
      vecMul_one] at aux
    intro i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun aux i

/-- In particular this applies with the Laurent series field of K. -/
theorem signed_fraction_regular (E : Type*) [Field E]
    [Algebra (PowerSeries K) E] [IsFractionRing (PowerSeries K) E]
    {A : Matrix (Fin 2) (Fin 2) (PowerSeries K)}
    {Y f : Fin 2 → PowerSeries K} {h t : PowerSeries K}
    (hh : h ≠ 0) (hA : (A.map constantCoeff).det ≠ 0)
    (he : ∀ j, Y j * h = (f ᵥ* A) j * t) :
    ∃ F : Fin 2 → PowerSeries K, Y = F ᵥ* A ∧ ∀ i,
      algebraMap (PowerSeries K) E (F i) =
        algebraMap (PowerSeries K) E (f i * t) / algebraMap (PowerSeries K) E h := by
  obtain ⟨F, hY, hF⟩ := signed_regular_decomposition hh hA he
  refine ⟨F, hY, fun i => ?_⟩
  have hn : algebraMap (PowerSeries K) E h ≠ 0 := by
    intro hz
    exact hh (IsFractionRing.injective (PowerSeries K) E (hz.trans (map_zero _).symm))
  rw [eq_div_iff hn, ← map_mul, hF]

end Q484.Signed

