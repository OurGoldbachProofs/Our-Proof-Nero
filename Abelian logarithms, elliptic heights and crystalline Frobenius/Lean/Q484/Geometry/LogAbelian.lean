import Q484.Geometry.LogNatural

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety
noncomputable section

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    (A B : AbelianVariety K) {d b : ℕ}

theorem normalizedLog_natural (f : A.variety ⟶ B.variety) [IsMonHom f]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (D : B.parameters (Fin b)) (goodD : B.goodParameters D)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (log : A.points →+ (Fin d → L)) (hn : A.normalizedLog p C log)
    (log' : B.points →+ (Fin b → L)) (hn' : B.normalizedLog p D log')
    (x : A.points) :
    log' (Additive.ofMul (x.toMul ≫ f)) = Matrix.toLin'
      ((A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (D.pull f (MonObj.one_comp (X := fieldSource K) f))).map (algebraMap K L)) (log x) :=
  A.trivialExtension.normalizedLog_natural C (A.trivial_goodParameters C good)
    B.trivialExtension f D (B.trivial_goodParameters D goodD) p log hn log' hn' x

end
end Q484.Geometry.AbelianVariety

