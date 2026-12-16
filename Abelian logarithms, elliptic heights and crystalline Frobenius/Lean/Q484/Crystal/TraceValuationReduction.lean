import Q484.Crystal.TraceResidueHom
import Q484.Crystal.TraceResidueMap
import Q484.Crystal.TraceResidueSurj
import Q484.Crystal.TraceValuationRoot

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing
noncomputable section

variable {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq L]
    (B : ValuationSubring L) [DecidableEq (ResidueField B)]
    [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)]
    (W : WeierstrassCurve B) [(W.map B.toSubring.subtype).IsElliptic]
    [(W.map (residue B)).IsElliptic]

theorem trace_valuation_reduction
    (inf : ∀ P Q, traceResidueMap B W P = 0 → traceResidueMap B W Q ≠ 0 →
      traceResidueMap B W (P+Q) = traceResidueMap B W Q) :
    ∃ red : (W.map B.toSubring.subtype).toAffine.Point →+ (W.map (residue B)).toAffine.Point,
      Function.Surjective red ∧
      TracePointResidue B.toSubring.subtype (residue B) (W.map B.toSubring.subtype)
        (W.map (residue B)) red := by
  have hr := traceResidueMap_spec B W
  have hs := TracePointResidue.surjective B.toSubring.subtype (residue B) hr W rfl rfl
    (show Function.Surjective (residue B) from residue_surjective) (trace_valuation_root B)
  let red := traceResidueHom (B := ↥B) B.toSubring.subtype (residue B) W _ hr hs inf
  exact ⟨red,hs,hr⟩

end
end Q484.Crystal
