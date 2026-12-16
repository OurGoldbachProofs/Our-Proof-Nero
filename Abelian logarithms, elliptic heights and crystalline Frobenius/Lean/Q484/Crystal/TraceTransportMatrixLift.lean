import Q484.Crystal.TraceTransportMatrixAction

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
    {N M q : ℕ} {f : R →+* S}

theorem TraceFrobAction.matrix_map (gg : g.IsDPMorphism d f)
    (P : TraceFrobAction g N A W q)
    (Q : TraceFrobAction d M (A.map f) (W.map f) q) :
    P.matrix.map f = Q.matrix := by
  letI : Algebra R S := f.toAlgebra
  exact TraceFrobAction.matrix_scalar (R := R) (S := S) gg P Q

end Q484.Crystal
