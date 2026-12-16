import Q484.Crystal.TraceOpenPullback
import Q484.Crystal.TraceLocalizationGen

namespace Q484.Crystal

theorem trace_common_of_localization {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k) (W : WeierstrassCurve.Affine B)
    (A : Type*) [CommRing A] [Algebra B A] [Algebra W.CoordinateRing A]
    [IsScalarTower B W.CoordinateRing A] (d : W.CoordinateRing) [IsLocalization.Away d A]
    (S Y : Bool → A) (hx : S false = pdLocX W A) (hy : S true = pdLocY W A)
    (E V : WeierstrassCurve L) (U : WeierstrassCurve k)
    (q : E.toAffine.Point → V.toAffine.Point) (β : U.toAffine.Point → U.toAffine.Point)
    (h : TraceOpenPullback S i Y E V q) (hs : TraceOpenPullback S r Y U U β) :
    ∃ P Q : Bool → MvPolynomial Bool B,
      TraceCommonFormula i E V q P Q ∧ TraceCommonFormula r U U β P Q := by
  choose P Q hQ hP using fun b => traceLocalizationGen W A d S hx hy (Y b)
  have rep := fun b => And.intro (hQ b) (hP b)
  exact ⟨P,Q,trace_formula_of_pullback S i Y E V q h P Q rep,
    trace_formula_of_pullback S r Y U U β hs P Q rep⟩

end Q484.Crystal
