import Q484.CrystalFull.TransportIteratedTrunc
import Q484.CrystalFull.TransportIteratedDeriv

namespace Q484.Crystal
open Polynomial
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal S} (h : DividedPowers I) {z : S}
    (D : Derivation R S S) {N : ℕ} (pos : 0 < N) (hN : (N:S) = 0)
local notation "π" => AdjoinRoot.mk (X^N : S[X])

include pos hN in
theorem transport_iterated_trunc_homotopy (hz : z ∈ I) (hc : compatiblePD R h z)
    (A B U V : S[X])
    (ha : π (transportCoeffDeriv D A) = π (derivative U))
    (hb : π (transportCoeffDeriv D B) = π (derivative V))
    (wedge : π (U*B) = π (A*V)) :
    D (transportIterated h z A B) =
      pdAtZero h z A * (V.eval z + B.eval z * D z) - pdAtZero h z B * U.eval 0 := by
  have ea : transportIterated h z (transportCoeffDeriv D A) B =
      transportIterated h z (derivative U) B := by
    obtain ⟨G,hG⟩ := AdjoinRoot.mk_eq_zero.mp ((map_sub π _ _).trans (sub_eq_zero.mpr ha) :
      π (transportCoeffDeriv D A - derivative U) = 0)
    have e := (transport_iterated_trunc h z pos hN G B).1
    rw [← hG,map_sub,LinearMap.sub_apply] at e
    exact sub_eq_zero.mp e
  have eb : transportIterated h z A (transportCoeffDeriv D B) =
      transportIterated h z A (derivative V) := by
    obtain ⟨G,hG⟩ := AdjoinRoot.mk_eq_zero.mp ((map_sub π _ _).trans (sub_eq_zero.mpr hb) :
      π (transportCoeffDeriv D B - derivative V) = 0)
    have e := (transport_iterated_trunc h z pos hN A G).2
    rw [← hG,map_sub] at e
    exact sub_eq_zero.mp e
  rw [transport_iterated_deriv h D hz hc,ea,eb,transport_iterated_left,
    trace_pd_trunc_zero h pos hN z _ _ wedge]
  linear_combination transport_iterated_right h z hz A V

end Q484.Crystal
