import Q484.Crystal.TraceRatiosShift
import Q484.Crystal.TraceResidueMap
import Q484.Crystal.TraceResidueRatios
import Q484.Crystal.TraceResidueInfinity

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing

theorem trace_residue_infinity {L : Type*} [Field L] [DecidableEq L]
    (B : ValuationSubring L) (E : WeierstrassCurve B)
    [(E.map B.toSubring.subtype).IsElliptic] [(E.map (residue B)).IsElliptic]
    (P Q : (E.map B.toSubring.subtype).toAffine.Point)
    (hp : traceResidueMap B E P = 0) (hq : traceResidueMap B E Q ≠ 0) :
    traceResidueMap B E (P+Q) = traceResidueMap B E Q := by
  refine trace_residue_infinity_of_ratios (B := ↥B) B.toSubring.subtype (residue B)
    E _ (traceResidueMap_spec B E) ?_ P Q hp hq
  intro x y h hn
  obtain ⟨hx,hy,rat⟩ := trace_residue_ratios B E x y h hn
  exact trace_residue_ratios_shift B x y hx (fun e => hy (by rw [e]; exact B.zero_mem)) rat

end Q484.Crystal

