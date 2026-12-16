import Q484.Crystal.TraceValuationReduction
import Q484.Crystal.TraceResidueInfinityFull

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing

theorem trace_valuation_reduction_of_model {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    (B : ValuationSubring L) [DecidableEq (ResidueField B)]
    [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve L) [E.IsElliptic]
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic]
    (hE : E = W.map B.toSubring.subtype) (hU : U = W.map (residue B)) :
    ∃ red : E.toAffine.Point →+ U.toAffine.Point, Function.Surjective red ∧
      TracePointResidue B.toSubring.subtype (residue B) E U red := by
  subst E U
  exact trace_valuation_reduction B W (trace_residue_infinity B W)

end Q484.Crystal
