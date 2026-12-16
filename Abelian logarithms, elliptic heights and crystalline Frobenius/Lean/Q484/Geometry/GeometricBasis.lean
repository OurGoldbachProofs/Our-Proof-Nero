import Q484.Geometry.NumberBasis
import Q484.Spread.GroupExtension

open CategoryTheory AlgebraicGeometry Module Q484.Spread
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Geometry.AbelianVariety

theorem geometric_basisLog_independent
    {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (A : AbelianVariety F) {n : ℕ} (b : Basis (Fin n) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (main : allPlacesAbelianLogarithm) (x : A.points)
    (hx : DenseRange (fun m : ℤ => pointSupport (baseChangeAbelian K A).variety
        (m • (baseChangeModel K A.variety).extend (baseChange_respectsAdd K A.variety) x).toMul)) :
    AlgebraicIndependent K (A.basisLog b p L x) :=
  A.basisLog_independent_numberField (baseChangeAbelian K A) (baseChangeModel K A.variety)
    (baseChange_respectsAdd K A.variety) b p L hd main x hx

end Q484.Geometry.AbelianVariety

