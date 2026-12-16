import Q484.CrystalFull.TransportCanonicalGenerator
import Q484.CrystalFull.TransportTop
import Q484.CrystalFull.TransportDegreeLog

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 6000000

theorem transport_top_canonical_degree {p n N q : ℕ}
    {g : DividedPowers (Ideal.span {(p:R)})} (pn : (p:R)^n = 0)
    (P : TraceFrobAction g N W W q) :
    ∃ (δ : Derivation R T T) (ω : KaehlerDifferential R U),
      ω = (traceTransportBasis W).ω.val.1.1 ∧
      (∀ t, δ t • KaehlerDifferential.map R R U T ω = D R T t) ∧
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      -3 * transportTopMap (traceTransportBasis W) δ P.cover P.start ω
        (traceTransportBasis W).η.val.2 = -3 * (q:R) := by
  obtain ⟨δ,ω,v,canonical,left,right,glue,normal,hδ,ex,ord,_⟩ := transport_curve_canonical_generator W
  refine ⟨δ,ω,canonical,hδ,ex,?_⟩
  have hb := transport_top_boundary (traceTransportBasis W) δ P.cover P.start P.stop
    ω v ex left right glue normal
  refine (traceTransportBasis W).transport_trace_degree _ hb _ ord _ ?_
  have nil : ∀ t ∈ (Ideal.span {(p:R)}).map (algebraMap R T), IsNilpotent t := by
    intro t ht
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at ht
    obtain ⟨a,rfl⟩ := ht
    exact ⟨n,by rw [mul_pow,← map_pow,pn,map_zero,zero_mul]⟩
  have h := transport_action_log W P nil δ ex
  obtain ⟨_,_,_,_,_,_,⟨A⟩⟩ := P.real.2.2
  have pair := A.pair (P.cover.l P.start) (pdInfZ W T) (pdLocY W T)
  rw [← A.ef] at pair
  change (traceTransportBasis W).transportResidue
    (δ.liftKaehlerDifferential (P.cover.both.pull (P.cover.l P.start)
      ((pdInfZ W T * δ (pdLocY W T)) • KaehlerDifferential.map R R U T ω))) = _
  rw [mul_smul,hδ,pair,map_smul δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D,smul_eq_mul]
  exact h.trans (by rw [ord,mul_comm])

end Q484.Crystal





