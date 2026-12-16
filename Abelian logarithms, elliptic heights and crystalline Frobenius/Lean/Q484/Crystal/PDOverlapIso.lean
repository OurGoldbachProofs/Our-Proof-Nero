import Q484.Crystal.PDOverlapEquiv

namespace Q484.Crystal
noncomputable section
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)

abbrev pdAffineIntersection := Localization.Away (AdjoinRoot.root V.polynomial)
abbrev pdInfinityIntersection := Localization.Away (AdjoinRoot.root (pdInfinityPolynomial V))

def pdOverlapIso : pdAffineIntersection V ≃ₐ[R] pdInfinityIntersection V :=
  (pdOverlapEquiv V (pdAffineIntersection V) (pdInfinityIntersection V)).choose

theorem pdOverlapIso_coordinates :
    pdOverlapIso V (pdLocX V (pdAffineIntersection V)) =
      pdInfX V (pdInfinityIntersection V) * pdOverlapIso V (pdLocY V (pdAffineIntersection V)) ∧
    pdInfZ V (pdInfinityIntersection V) * pdOverlapIso V (pdLocY V (pdAffineIntersection V)) = 1 ∧
    (pdOverlapIso V).symm (pdInfX V (pdInfinityIntersection V)) =
      pdLocX V (pdAffineIntersection V) * (pdOverlapIso V).symm (pdInfZ V (pdInfinityIntersection V)) ∧
    pdLocY V (pdAffineIntersection V) * (pdOverlapIso V).symm (pdInfZ V (pdInfinityIntersection V)) = 1 :=
  (pdOverlapEquiv V (pdAffineIntersection V) (pdInfinityIntersection V)).choose_spec

end
end Q484.Crystal
