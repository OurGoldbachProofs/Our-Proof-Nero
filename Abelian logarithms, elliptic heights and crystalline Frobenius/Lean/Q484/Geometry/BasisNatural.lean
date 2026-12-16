import Q484.Geometry.BasisLog
import Q484.Geometry.LogAbelian

open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (A B : AbelianVariety K) {n m : ℕ}
    (a : Basis (Fin n) K (lieSpace A.variety A.origin))
    (b : Basis (Fin m) K (lieSpace B.variety B.origin))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [Algebra K L]

theorem basisLog_natural (f : A.variety ⟶ B.variety) [IsMonHom f]
    (D : B.parameters (Fin m)) (hd : B.goodParameters D)
    (ed : ∀ v i, Lie.eval B.variety B.origin v (D.germ i) = b.repr v i)
    (x : A.points) :
    Matrix.toLin'
      (fun (i : Fin m) (j : Fin n) => algebraMap K L (Lie.eval A.variety A.origin (a j)
        ((D.pull f (MonObj.one_comp (X := fieldSource K) f)).germ i))) (A.basisLog a p L x) =
      B.basisLog b p L (Additive.ofMul (x.toMul ≫ f)) := by
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart a
  have hv (j : Fin n) : A.trivialExtension.coordinateVector C hc j = a j := by
    apply hc.2.1
    refine (A.trivialExtension.coordinateVector_spec C hc j).trans ?_
    funext i
    change (Pi.single j (1 : K) : Fin n → K) i = Lie.eval A.trivialExtension.total A.trivialExtension.origin (a j) (C.germ i)
    rw [ec, Basis.repr_self]
    by_cases hij : i = j <;> simp [hij, Finsupp.single_apply, Pi.single_apply]
  have h := A.normalizedLog_natural B f C hc D hd p (A.basisLog a p L)
    (A.basisLog_normalized a p L C hc ec) (B.basisLog b p L)
    (B.basisLog_normalized b p L D hd ed) x
  rw [h]
  refine congrArg (fun M : Matrix (Fin m) (Fin n) L => Matrix.toLin' M (A.basisLog a p L x)) ?_
  ext i j
  rw [← hv j]
  rfl

end Q484.Geometry.AbelianVariety




