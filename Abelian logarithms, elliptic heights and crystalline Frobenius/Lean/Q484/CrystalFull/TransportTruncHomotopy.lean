import Q484.CrystalFull.TransportEvalDeriv
import Q484.CrystalFull.TransportIteratedHomotopy
import Q484.Crystal.TraceTransportTruncLinear

namespace Q484.Crystal
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {N : ℕ}
local notation "A" => AdjoinRoot (X^N : S[X])
local notation "π" => AdjoinRoot.mk (X^N : S[X])
local notation "t" => AdjoinRoot.root (X^N : S[X])
set_option maxHeartbeats 4000000

private theorem transport_get_poly (x : A) : ∃ P : S[X], π P = x := by
  induction x using AdjoinRoot.induction_on with
  | ih P => exact ⟨P,rfl⟩

theorem transport_trunc_homotopy {I : Ideal S} (h : DividedPowers I)
    (pos : 0 < N) (hN : (N:S) = 0) (d : Derivation R A A)
    (hd : ∀ P : S[X], d (π P) = π (transportCoeffDeriv D P))
    (s e : A →ₐ[S] S) (hs : s t = 0) (he : e t ∈ I)
    (hc : compatiblePD R h (e t)) (a b u v : A)
    (ha : d a = traceRootDeriv hN u) (hb : d b = traceRootDeriv hN v)
    (cross : u*b = a*v) :
    ∃ x, D x = traceTruncBetween h pos hN 0 (e t) a * (e v + e b * D (e t)) -
      traceTruncBetween h pos hN 0 (e t) b * s u := by
  obtain ⟨P,rfl⟩ := transport_get_poly a
  obtain ⟨Q,rfl⟩ := transport_get_poly b
  obtain ⟨U,rfl⟩ := transport_get_poly u
  obtain ⟨V,rfl⟩ := transport_get_poly v
  rw [hd,trace_root_deriv_mk] at ha hb
  rw [← map_mul,← map_mul] at cross
  refine ⟨transportIterated h (e t) P Q,?_⟩
  rw [trace_trunc_between_mk h pos hN (I.zero_mem) he,
    trace_trunc_between_mk h pos hN (I.zero_mem) he,sub_zero,
    transport_trunc_eval e,transport_trunc_eval e,transport_trunc_eval s,hs]
  exact transport_iterated_trunc_homotopy h D pos hN he hc P Q U V ha hb cross

end Q484.Crystal
