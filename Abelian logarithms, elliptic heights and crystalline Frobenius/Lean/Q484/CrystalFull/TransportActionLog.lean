import Q484.CrystalFull.TransportLogReduction
import Q484.CrystalFull.TransportDlog

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "T" => pdAffineIntersection W
set_option maxHeartbeats 5000000

theorem transport_action_log {J : Ideal R} {g : DividedPowers J} {N q : ℕ}
    (P : TraceFrobAction g N W W q)
    (nil : ∀ t ∈ J.map (algebraMap R T), IsNilpotent t)
    (δ : Derivation R T T) (ex : ∀ x, (traceTransportBasis W).transportResidue (δ x) = 0) :
    let f := P.cover.both.f (P.cover.l P.start)
    (traceTransportBasis W).transportResidue (f (pdInfZ W T) * δ (f (pdLocY W T))) =
      (q:R) * (traceTransportBasis W).transportResidue (pdInfZ W T * δ (pdLocY W T)) := by
  intro f
  obtain ⟨K,h,_,_,e,hg,_⟩ := P.real.2.2
  obtain ⟨_,hy⟩ := trace_transport_overlap_coordinates W
  have eq : f (pdLocY W T) = algebraMap U T P.start.val.2 :=
    (P.cover.lf P.start (traceFrobY W)).trans (congrArg (algebraMap U T) (P.affine P.start).2)
  refine transport_dlog_reduction δ _ ex h g hg (fun t ht => nil t (e ▸ ht)) _ _ _ _ q hy
    (by rw [← map_mul,hy,map_one]) ?_
  have hm := Ideal.mem_map_of_mem (algebraMap U T) (Ideal.Quotient.eq.mp P.start.property.2.2)
  rw [Ideal.map_map,← IsScalarTower.algebraMap_eq R U T,map_sub,map_pow (algebraMap U T) (traceFrobY W) q] at hm
  rw [eq]
  exact hm

end Q484.Crystal


