import Q484.CrystalFull.TransportChartCoeff
import Q484.CrystalFull.TransportRawRows
import Q484.CrystalFull.TransportRawDescend
import Q484.CrystalFull.TransportRawTop
import Q484.CrystalFull.TransportCanonicalDegree

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
set_option maxHeartbeats 9000000

theorem transport_action_det_three {p n N q : ℕ}
    {g : DividedPowers (Ideal.span {(p:R)})} (pn : (p:R)^n = 0)
    (P : TraceFrobAction g N W W q) : -3 * P.matrix.det = -3 * (q:R) := by
  obtain ⟨δ,ω,canonical,span,ex,deg⟩ := transport_top_canonical_degree W pn P
  subst ω
  obtain ⟨normal,left,right⟩ := transport_chart_coeff W δ span
  let B := traceTransportBasis W
  have act (a : R × R) : P.cover.homologyMap P.start P.stop (B.equiv a) =
      B.equiv (P.coords a) :=
    (B.equiv.apply_symm_apply _).symm
  obtain ⟨u,hu⟩ := transport_pull_representative B P.cover P.start P.stop _ _ (act (1,0))
  obtain ⟨v,hv⟩ := transport_pull_representative B P.cover P.start P.stop _ _ (act (0,1))
  have changePair := transport_raw_descend B δ _ _ _ _ u v hu hv ex left right
  have e₁ : B.vector (1,0) = B.ω := by
    change (1:R) • B.ω + (0:R) • B.η = _
    rw [one_smul,zero_smul,add_zero]
  have e₂ : B.vector (0,1) = B.η := by
    change (0:R) • B.ω + (1:R) • B.η = _
    rw [one_smul,zero_smul,zero_add]
  rw [e₁,e₂,transport_raw_top B P.cover P.start P.stop δ P.real ex span] at changePair
  have e := (changePair.trans (transport_raw_rows W δ normal (P.coords (1,0)) (P.coords (0,1))))
  have det : transportTopMap B δ P.cover P.start B.ω.val.1.1 B.η.val.2 = P.matrix.det := by
    rw [Matrix.det_fin_two]
    exact e
  rw [← det]
  exact deg

end Q484.Crystal
