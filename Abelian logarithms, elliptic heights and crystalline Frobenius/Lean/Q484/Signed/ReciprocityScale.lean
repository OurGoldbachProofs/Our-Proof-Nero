import Mathlib

namespace Q484.Signed

open PowerSeries Matrix

variable {L R : Type*} [Field L] [CommRing R] (φ : R →+* L)
    (z roots f : Fin 2 → PowerSeries L) (col : Fin 2 → PowerSeries R)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))

/- §8.1, 3537–3569. The extra comparison in the right side uses
   the same class and the same period for both signed Coleman maps.
   The analytic root decomposition alone says nothing about col. -/
theorem reciprocity_scale_iff (hA : (A.map constantCoeff).det ≠ 0)
    (d : L) (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j) :
    (∀ i, PowerSeries.map φ (col i) = C d * f i) ↔
      z = (fun i => PowerSeries.map φ (col i)) ᵥ* A := by
  have he : z = (fun i => C d * f i) ᵥ* A := by
    funext j
    rw [recip, decomp]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · intro hc
    rw [funext hc]
    exact he
  · intro hc
    have hu : IsUnit A.det := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      simpa only [Matrix.det_fin_two, map_sub, map_mul, Matrix.map_apply] using hA
    have eq := congrArg (fun v => v ᵥ* A⁻¹) (hc.symm.trans he)
    simp only [vecMul_vecMul, Matrix.mul_nonsing_inv A hu, vecMul_one] at eq
    exact fun i => congrFun eq i

theorem reciprocity_scale_unique (hA : (A.map constantCoeff).det ≠ 0)
    (d e : L) (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    (compare : z = (fun i => PowerSeries.map φ (col i)) ᵥ* A)
    (coleman : ∀ i, PowerSeries.map φ (col i) = C e * f i)
    (hn : ∃ i, f i ≠ 0) : d = e := by
  obtain ⟨i, hi⟩ := hn
  have hc := (reciprocity_scale_iff φ z roots f col A hA d recip decomp).mpr compare i
  have he := mul_right_cancel₀ hi (hc.symm.trans (coleman i))
  simpa using congrArg (constantCoeff (R := L)) he

end Q484.Signed
