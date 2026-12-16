import Q484.Geometry.BasisLog
import Q484.Geometry.LogAbelian

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (A : AbelianVariety K) {n m : ℕ}
    (a : Basis (Fin n) K (lieSpace A.variety A.origin))
    (b : Basis (Fin m) K (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [Algebra K L]

theorem basisLog_change (x : A.points) :
    A.basisLog b p L x = Matrix.toLin'
      (fun (i : Fin m) (j : Fin n) => algebraMap K L (b.repr (a j) i))
      (A.basisLog a p L x) := by
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart a
  have hv (j : Fin n) : A.trivialExtension.coordinateVector C hc j = a j := by
    apply hc.2.1
    refine (A.trivialExtension.coordinateVector_spec C hc j).trans ?_
    funext i
    change (Pi.single j (1 : K) : Fin n → K) i = Lie.eval A.trivialExtension.total A.trivialExtension.origin (a j) (C.germ i)
    rw [ec, Basis.repr_self]
    by_cases hij : i = j <;> simp [hij]
  obtain ⟨D,hd,ed⟩ := A.trivialExtension.basisChart b
  have hz : A.trivialExtension.ambientCoord D (0 : A.trivialExtension.ambientPoints L) = 0 := by
    rw [← map_zero (restrictPoints A.trivialExtension.total (fieldPointArrow K L)),
      A.trivialExtension.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap K L) (hd.1 i)).trans (map_zero _)
  refine (A.trivialExtension.normalizedLog_change C hc D p hz (A.basisLog a p L)
    (A.basisLog_normalized a p L C hc ec) (A.basisLog b p L)
    (A.basisLog_normalized b p L D hd ed) x).trans ?_
  refine congrArg (fun M : Matrix (Fin m) (Fin n) L => Matrix.toLin' M (A.basisLog a p L x)) ?_
  ext i j
  change algebraMap K L (Lie.eval A.trivialExtension.total A.trivialExtension.origin
    (A.trivialExtension.coordinateVector C hc j) (D.germ i)) = _
  rw [hv, ed]

end Q484.Geometry.AbelianVariety
