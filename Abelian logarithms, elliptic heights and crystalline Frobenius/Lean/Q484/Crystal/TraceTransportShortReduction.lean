import Q484.Crystal.TraceTransportSmallExtend
import Q484.Crystal.TraceTransportSmallU

namespace Q484.Crystal
open TrivSqZeroExt WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
set_option maxHeartbeats 2400000

theorem trace_transport_short_reduction (v : R →+* DualNumber R)
    (hv : ∀ x, (v x).fst = x) (E : WeierstrassCurve.Affine R) (g : DualNumber R →+* DualNumber S)
    :
    ∀ (T : Type u) [CommRing T] (π : DualNumber S →+* T), π (g DualNumber.eps) = 0 →
    ((E.map (algebraMap R (DualNumber R))).map g).map π =
      ((E.map v).map g).map π := by
  intro T _ π hp
  have eq (x : R) : π (g (algebraMap R (DualNumber R) x)) = π (g (v x)) := by
    symm
    have he : v x - algebraMap R (DualNumber R) x =
          DualNumber.eps * inl (v x).snd := by
      change v x - inl x = _
      apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul,hv]
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,he,map_mul,map_mul,hp,zero_mul]
  rw [WeierstrassCurve.ext_iff]
  simp only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,eq,and_self]

end Q484.Crystal
