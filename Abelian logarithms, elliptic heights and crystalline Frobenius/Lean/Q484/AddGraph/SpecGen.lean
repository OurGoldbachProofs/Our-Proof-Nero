import Q484.AddGraph.ClosedGen
import Q484.Local.DualTranslate

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
namespace Q484.AddGraph

/-- Algebra generators on an affine chart give generators of its global sections. -/
theorem specGen {K R I : Type} [Field K] [CommRing R] [Algebra K R]
    (x : I → R) (hx : Function.Surjective (MvPolynomial.aeval (R := K) x)) :
    letI : Algebra K Γ(Spec (.of R), ⊤) :=
      sectionAlgebra (A := Over.mk (chartBase K R)) ⊤
    Function.Surjective (MvPolynomial.aeval (R := K)
      (fun i => (Scheme.ΓSpecIso (.of R)).inv (x i))) := by
  letI : IsClosedImmersion (𝟙 (Spec (.of R))) :=
    IsClosedImmersion.of_surjective_of_isAffine _ (fun s => ⟨s, rfl⟩)
  exact closedGen (Over.mk (chartBase K R)) (𝟙 (Spec (.of R)))
    (Category.id_comp (chartBase K R)) x hx

end Q484.AddGraph
