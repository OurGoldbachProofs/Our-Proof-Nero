import Q484.Crystal.TraceTransportMatrixLift

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    {N M q : ℕ}

theorem TraceFrobAction.matrix_map_eq
    {A' W' : WeierstrassCurve.Affine S} [A'.IsElliptic] [W'.IsElliptic]
    {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
    {f : R →+* S} (gg : g.IsDPMorphism d f)
    (P : TraceFrobAction g N A W q) (Q : TraceFrobAction d M A' W' q)
    (eA : A.map f = A') (eW : W.map f = W') :
    P.matrix.map f = Q.matrix := by
  subst A' W'
  exact TraceFrobAction.matrix_map gg P Q

theorem TraceFrobAction.matrix_map_factor {I J : Ideal R} (h : I ≤ J)
    {D₀ : Ideal (R ⧸ I)} {D₁ : Ideal (R ⧸ J)}
    {g : DividedPowers D₀} {d : DividedPowers D₁}
    (gg : g.IsDPMorphism d (Ideal.Quotient.factor h))
    (P : TraceFrobAction g N (A.map (Ideal.Quotient.mk I)) (W.map (Ideal.Quotient.mk I)) q)
    (Q : TraceFrobAction d M (A.map (Ideal.Quotient.mk J)) (W.map (Ideal.Quotient.mk J)) q) :
    P.matrix.map (Ideal.Quotient.factor h) = Q.matrix := by
  refine TraceFrobAction.matrix_map_eq gg P Q ?_ ?_
  · exact congrArg (fun f : R →+* R ⧸ J => A.map f) (Ideal.Quotient.factor_comp_mk h)
  · exact congrArg (fun f : R →+* R ⧸ J => W.map f) (Ideal.Quotient.factor_comp_mk h)

end Q484.Crystal
