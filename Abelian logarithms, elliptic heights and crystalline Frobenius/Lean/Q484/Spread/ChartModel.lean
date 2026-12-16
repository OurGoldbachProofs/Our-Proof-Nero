import Q484.Spread.ChartEquiv

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Spread.Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {ρ : Type} [Fintype ρ]

theorem goodParameters_iff (M : Model A.variety B.variety)
    (h₀ : B.origin.left ≫ M.proj = fieldSpecMap F K ≫ A.origin.left) (C : A.parameters ρ) :
    B.goodParameters (pullChart C M.proj h₀) ↔ A.goodParameters C :=
  M.chartGood_iff h₀ C

theorem vectorGoodParameters_iff {E : VectorExtension A} {D : VectorExtension B}
    (M : Model E.total D.total)
    (h₀ : D.origin.left ≫ M.proj = fieldSpecMap F K ≫ E.origin.left) (C : E.parameters ρ) :
    D.goodParameters (pullChart C M.proj h₀) ↔ E.goodParameters C := by
  let := E.tangent_finite
  exact Q484.Spread.chartGood_iff M.proj h₀ M.cartesian C

end Q484.Spread.Model
