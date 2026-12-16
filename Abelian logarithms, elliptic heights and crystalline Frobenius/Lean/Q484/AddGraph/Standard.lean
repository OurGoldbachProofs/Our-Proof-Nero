import Q484.AddGraph.Model
import Q484.AddGraph.ChartGen
import Q484.AddGraph.SpecGen
import Q484.AddGraph.ChartEval

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddGraph
noncomputable section
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (a : Fin 3 → I)

abbrev rings (r : Fin 3) : Type := Γ(A.variety.left, e ⁻¹ᵁ U K (a r))

def ratios (r : Fin 3) (j : I) : rings A e a r :=
  e.app (U K (a r)) (sectionEquiv K (a r) (ratio K (a r) j))

abbrev chartObj (r : Fin 3) := factor (K := K) (rings A e a) r

def chartMap (r : Fin 3) : chartObj A e a r ⟶ A.variety :=
  Over.homMk ((affine_U K (a r)).preimage e).fromSpec
    (sectionAlgebra_fromSpec (A := A.variety) _ ((affine_U K (a r)).preimage e))

def chartVars (r : Fin 3) (j : I) : Γ((chartObj A e a r).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (rings A e a r))).inv (ratios A e a r j)

abbrev Standard := Model A (rings A e a) (chartMap A e a)

theorem standard_exists : Nonempty (Standard A e a) :=
  exists_model A _ _

variable (he : e ≫ projection I K = A.variety.hom)
include he in
theorem chartVars_gen (r : Fin 3) :
    Function.Surjective (MvPolynomial.aeval (R := K) (chartVars A e a r)) :=
  specGen (K := K) (ratios A e a r) (chartGen A.variety e he (a r))

include he in
theorem standard_gen (D : Standard A e a) :
    Function.Surjective (MvPolynomial.aeval (R := K) (D.coord (ratios A e a))) :=
  D.generated _ (fun r => chartGen A.variety e he (a r))

end
end Q484.AddGraph
