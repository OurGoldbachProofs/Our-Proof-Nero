import Q484.CrystalFull.LiftSingle
import Q484.CrystalFull.LiftPointFamily

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter

theorem MarkedReduction.generic_graph {K k : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] [Infinite K] [Field k]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)]
    {V : WeierstrassCurve k} {T : Bool × Bool → MvPolynomial Bool k}
    (m : MarkedReduction B V T) :
    letI := m.goodGeneric
    ∃ U, represents m.generic U m.lift := by
  letI := m.goodGeneric
  letI := m.goodSpecial
  letI := m.goodTarget
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  haveI : Infinite m.special.toAffine.Point := infinite_affine_points m.special.toAffine
  obtain ⟨r,surj,hr⟩ := trace_valuation_reduction_of_model B m.model m.generic m.special
    m.he.symm m.hd.symm
  have same : (r : m.generic.toAffine.Point → m.special.toAffine.Point) = m.reduction :=
    TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) hr m.residueRule
  apply graph_of_nonzero_rational m.generic m.lift m.rational
  intro hz
  obtain ⟨y,hy⟩ := (nonzero_at_generic_point m.target m.special m.marking m.action _ m.graph).exists
  obtain ⟨x,rfl⟩ := surj y
  have h := m.commutes x
  rw [← same,hz] at h
  change m.marking (r 0) = m.action (m.marking (r x)) at h
  rw [map_zero,map_zero] at h
  apply hy
  rw [← h,map_zero]

end Q484.CrystalFull

