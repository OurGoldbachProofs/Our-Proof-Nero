import Q484.Geometry.LogNatural

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}

theorem normalizedLog_same_differentials
    (C D : E.parameters (Fin d)) (hc : E.goodParameters C) (hd : E.goodParameters D)
    (hsame : ∀ v i, Lie.eval E.total E.origin v (C.germ i) =
      Lie.eval E.total E.origin v (D.germ i))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f g : E.points →+ (Fin d → L)) (hf : E.normalizedLog p C f)
    (hg : E.normalizedLog p D g) : f = g := by
  have hz : E.ambientCoord D (0 : E.ambientPoints L) = 0 := by
    rw [← map_zero (restrictPoints E.total (fieldPointArrow K L)), E.ambientCoord_extend]
    funext i
    rw [parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap K L) (hd.1 i)).trans (map_zero _)
  have hid : (E.coordinateMatrix C hc D).map (algebraMap K L) = 1 := by
    ext i j
    change algebraMap K L (Lie.eval E.total E.origin (E.coordinateVector C hc j) (D.germ i)) = _
    rw [← hsame, congrFun (E.coordinateVector_spec C hc j) i]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  apply AddMonoidHom.ext
  intro x
  rw [E.normalizedLog_change C hc D p hz f hf g hg x, hid]
  simp

end Q484.Geometry.VectorExtension

