import Q484.CrystalFull.LiftGraph
import Q484.Crystal.TraceLocalizationFormula
import Q484.Crystal.TraceTwoOpen

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial Filter

theorem represents_of_common {B L : Type*} [CommRing B] [Field L] [DecidableEq L]
    (i : B →+* L) (E : WeierstrassCurve L) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (P Q : Bool → MvPolynomial Bool B)
    (h : TraceCommonFormula i E E a P Q) :
    represents E (MvPolynomial.map i ∘ (fun j : Bool × Bool => if j.1 then Q j.2 else P j.2)) a := by
  unfold represents
  filter_upwards [h] with x hx
  refine ⟨hx.1,fun j => ?_,hx.2.1,fun j => ?_⟩
  · change eval _ (MvPolynomial.map i (Q j)) ≠ 0
    rw [MvPolynomial.eval_map]
    exact (hx.2.2 j).1
  · change _ = eval _ (MvPolynomial.map i (P j)) / eval _ (MvPolynomial.map i (Q j))
    rw [MvPolynomial.eval_map,MvPolynomial.eval_map]
    exact (hx.2.2 j).2

/-- Extract a single graph for both fibres from a principal open of
the integral morphism meeting the affine part of the special fibre. -/
theorem graph_of_model_chart {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B) (d : W.CoordinateRing)
    (A : Type*) [CommRing A] [Algebra B A] [Algebra W.CoordinateRing A]
    [IsScalarTower B W.CoordinateRing A] [IsLocalization.Away d A]
    (S Y : Bool → A) (hx : S false = pdLocX W A) (hy : S true = pdLocY W A)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic]
    (he : E = W.map B.toSubring.subtype) (hu : U = W.map (residue B))
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End U.toAffine.Point)
    (D : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) D)
    (t : U.toAffine.Point) (ht : t ≠ 0)
    (htd : eval (affineCoords U.toAffine t) (MvPolynomial.map (residue B) D) ≠ 0)
    (gen : TraceChartAction (B := ↥B) B.toSubring.subtype S Y E E a)
    (spec : TraceChartAction (residue B) S Y U U b) :
    ∃ T : Bool × Bool → MvPolynomial Bool B,
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents U (MvPolynomial.map (residue B) ∘ T) b := by
  obtain ⟨h,hs⟩ := trace_two_open_pullbacks B W d A S Y hx hy E E U he hu a b D hd t ht htd gen spec
  obtain ⟨P,Q,hg,hr⟩ := trace_common_of_localization (B := ↥B) B.toSubring.subtype (residue B)
    W A d S Y hx hy E E U a b h hs
  exact ⟨_,represents_of_common (B := ↥B) B.toSubring.subtype E a P Q hg,
    represents_of_common (residue B) U b P Q hr⟩

end Q484.CrystalFull
