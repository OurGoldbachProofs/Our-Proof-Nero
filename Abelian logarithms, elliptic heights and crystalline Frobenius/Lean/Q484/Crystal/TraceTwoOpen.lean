import Q484.Crystal.TraceOpenMorphism
import Q484.Crystal.TraceOpenLift
import Q484.Crystal.TraceValuationModel
import Q484.Crystal.TraceResidueClosed

namespace Q484.Crystal
open IsLocalRing MvPolynomial

def TraceChartAction {B L A : Type*} [CommRing B] [Field L] [CommRing A] [Algebra B A]
    (i : B →+* L) (S Y : Bool → A) (E V : WeierstrassCurve L)
    (q : E.toAffine.Point → V.toAffine.Point) : Prop :=
  ∀ x, x ≠ 0 → ∀ f : A →+* L,
    (∀ z, f (algebraMap B A z) = i z) → f ∘ S = affineCoords E.toAffine x →
    q x ≠ 0 ∧ f ∘ Y = affineCoords V.toAffine (q x)

theorem trace_two_open_pullbacks {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    (B : ValuationSubring L) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B) (d : W.CoordinateRing)
    (A : Type*) [CommRing A] [Algebra B A] [Algebra W.CoordinateRing A]
    [IsScalarTower B W.CoordinateRing A] [IsLocalization.Away d A]
    (S Y : Bool → A) (hx : S false = pdLocX W A) (hy : S true = pdLocY W A)
    (E V : WeierstrassCurve L) [E.IsElliptic] (U : WeierstrassCurve (ResidueField B))
    [U.IsElliptic] (he : E = W.map B.toSubring.subtype) (hu : U = W.map (residue B))
    (q : E.toAffine.Point → V.toAffine.Point) (β : U.toAffine.Point → U.toAffine.Point)
    (D : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) D)
    (t : U.toAffine.Point) (ht : t ≠ 0)
    (htd : eval (affineCoords U.toAffine t) (map (residue B) D) ≠ 0)
    (gen : TraceChartAction (B := ↥B) B.toSubring.subtype S Y E V q)
    (spec : TraceChartAction (residue B) S Y U U β) :
    TraceOpenPullback S B.toSubring.subtype Y E V q ∧ TraceOpenPullback S (residue B) Y U U β := by
  have closed : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨red,surj,hr⟩ := trace_valuation_reduction_of_model B W E U he hu
  obtain ⟨x,hx0,hxd⟩ := trace_open_lift (B := ↥B) B.toSubring.subtype (residue B) E U red hr
    surj D t ht htd
  exact ⟨trace_open_of_morphism (B := ↥B) B.toSubring.subtype W d A S Y hx hy E V he q D
    hd x hx0 hxd gen,trace_open_of_morphism (residue B) W d A S Y hx hy U U hu β D hd t ht htd spec⟩

end Q484.Crystal
