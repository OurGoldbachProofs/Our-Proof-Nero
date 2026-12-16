import Q484.Crystal.TraceTransportAffineCancel

namespace Q484.Crystal
variable {S : Type*} [CommRing S] [Algebra ℚ S]
    (W : WeierstrassCurve.Affine S) [W.IsElliptic]
local notation "ι₀" => algebraMap S W.CoordinateRing

theorem trace_transport_short_cancel (ω η : KaehlerDifferential S W.CoordinateRing)
    (h : (2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃) • ω =
      (2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃) • η) : ω = η := by
  obtain ⟨_,δ,_,_,_,hδ⟩ := trace_basis_u_differential_deriv W
  apply hδ.1
  have e := congrArg δ.liftKaehlerDifferential h
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  exact trace_transport_affine_cancel W _ _ e

end Q484.Crystal
