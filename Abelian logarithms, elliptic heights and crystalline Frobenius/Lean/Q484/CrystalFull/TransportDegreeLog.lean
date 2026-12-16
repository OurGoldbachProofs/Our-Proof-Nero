import Q484.CrystalFull.TransportActionLog
import Q484.CrystalFull.TransportCurveLog

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 5000000

theorem transport_action_degree_log {p n N q : ℕ}
    {g : DividedPowers (Ideal.span {(p:R)})} (pn : (p:R)^n = 0)
    (P : TraceFrobAction g N W W q) :
    let f := P.cover.both.f (P.cover.l P.start)
    ∃ δ : Derivation R T T,
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      (traceTransportBasis W).transportResidue (pdInfZ W T * δ (pdLocY W T)) = -3 ∧
      (traceTransportBasis W).transportResidue (f (pdInfZ W T) * δ (f (pdLocY W T))) =
        -3 * (q:R) := by
  intro f
  obtain ⟨δ,hex,hy,_⟩ := transport_curve_log W
  have nil : ∀ t ∈ (Ideal.span {(p:R)}).map (algebraMap R T), IsNilpotent t := by
    intro t ht
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at ht
    obtain ⟨a,rfl⟩ := ht
    exact ⟨n,by rw [mul_pow,← map_pow,pn,map_zero,zero_mul]⟩
  refine ⟨δ,hex,hy,?_⟩
  exact (transport_action_log W P nil δ hex).trans (by rw [hy,mul_comm])

end Q484.Crystal
