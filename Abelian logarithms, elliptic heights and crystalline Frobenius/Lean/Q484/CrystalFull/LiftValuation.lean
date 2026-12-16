import Q484.CrystalFull.LiftIntegral
import Q484.Crystal.TraceResidueCoords
import Q484.Crystal.TraceValuationModel
import Q484.Crystal.TraceResidueClosed

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem affine_reduction_of_residue {R K k : Type*} [CommRing R] [Field K] [Field k]
    (f : R →+* K) (red : R →+* k)
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    (r : E.toAffine.Point → D.toAffine.Point)
    (spec : TracePointResidue f red E D r) :
    affineReduction f red E.toAffine D.toAffine r := by
  constructor
  · intro z hz
    obtain ⟨x,hx,hr⟩ := trace_residue_coords f red E D r spec z hz
    exact ⟨x,hx.symm,hr.symm⟩
  · intro z hz y hy
    cases z with
    | zero => exact (hz rfl).elim
    | some a b h =>
      have ha : a = f (y false) := congrFun hy false
      have hb : b = f (y true) := congrFun hy true
      subst a b
      obtain ⟨hd,e⟩ := spec.integral (y false) (y true) h
      rw [e]
      refine ⟨(fun he => by cases he),?_⟩
      funext j
      cases j <;> rfl

theorem reduction_chart_exists {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point, Function.Surjective r ∧
      affineReduction B.toSubring.subtype (residue B) E.toAffine D.toAffine r := by
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  obtain ⟨r,surj,spec⟩ := trace_valuation_reduction_of_model B W E D he.symm hd.symm
  exact ⟨r,surj,affine_reduction_of_residue (R := ↥B) _ _ E D r spec⟩

end Q484.CrystalFull

