import Q484.Geometry.BasisLog
import Q484.Spread.ChartEquiv

open CategoryTheory AlgebraicGeometry Module Q484.Spread
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety

/-- The point is rational over F. Density is measured after base change to K.
The basis is defined over F, and independence holds over K. -/
theorem basisLog_independent_numberField
    {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [Algebra F K]
    (A : AbelianVariety F) (B : AbelianVariety K)
    (M : Model A.variety B.variety) (h : M.respectsAdd)
    {n : ℕ} (b : Basis (Fin n) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (main : allPlacesAbelianLogarithm) (x : A.points)
    (hx : DenseRange (fun m : ℤ => pointSupport B.variety (m • M.extend h x).toMul)) :
    AlgebraicIndependent K (A.basisLog b p L x) := by
  have he : B.origin.left ≫ M.proj = fieldSpecMap F K ≫ A.origin.left := by
    have e := M.extend_proj h 0
    rw [map_zero] at e
    exact e
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  let D : B.parameters (Fin n) := pullChart C M.proj he
  have hd' : B.goodParameters D := (M.chartGood_iff he C).mpr hc
  obtain ⟨log,hn,hi⟩ := main K p L hd B n D hd'
  have hres : A.normalizedLog p C (log.comp (M.extend h)) :=
    normalizedLog_pull C M.proj he (M.extend h) (M.extend_proj h) hn
  rw [A.normalizedLog_unique p C _ _ (A.basisLog_normalized b p L C hc ec) hres]
  exact hi _ ((B.cyclicDense_iff_denseRange _).mpr hx)

end Q484.Geometry.AbelianVariety
