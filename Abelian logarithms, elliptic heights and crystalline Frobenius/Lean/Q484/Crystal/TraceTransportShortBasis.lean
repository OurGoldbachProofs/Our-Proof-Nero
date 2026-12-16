import Q484.Crystal.TraceTransportAffineRows

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
variable {S : Type*} [CommRing S] (W : WeierstrassCurve.Affine S) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "ι₀" => algebraMap S U

theorem trace_transport_short_discriminant (c : S) (hc : 12*c = W.b₂) :
    let A := 12*c^2-2*W.b₄
    let B := 4*c^3-A*c-W.b₆
    A^3-27*B^2 = W.Δ := by
  have h := W.b_relation
  simp only [Δ, ← hc] at h ⊢
  linear_combination 36*c^2 * h

set_option maxHeartbeats 3000000 in
theorem trace_transport_short_basis (c : S) (hc : 12*c = W.b₂) :
    let A := 12*c^2-2*W.b₄
    let B := 4*c^3-A*c-W.b₆
    let X := traceFrobX W + ι₀ c
    let Y := 2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃
    IsUnit (A^3-27*B^2) ∧ Y^2 = 4*X^3-ι₀ A*X-ι₀ B ∧
      (2:U) • D S U Y = (12*X^2-ι₀ A) • traceAffineOmega W := by
  intro A B X Y
  have h := congrArg ι₀ hc
  simp only [b₂,map_add,map_mul,map_pow,map_ofNat] at h
  refine ⟨?_,?_,?_⟩
  · have hd : A^3-27*B^2 = W.Δ := trace_transport_short_discriminant W c hc
    rw [hd]
    exact W.isUnit_Δ
  · have eq := trace_transport_frob_basis_affine W
    rw [Affine.equation_iff'] at eq
    simp only [A,B,X,Y,b₄,b₆,map_add,map_sub,map_mul,map_pow,map_ofNat,
      Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] at eq ⊢
    linear_combination 4 * eq - (traceFrobX W)^2 * h
  · have h₂ : D S U 2 = 0 := by
      simpa only [map_ofNat] using (D S U).map_algebraMap (2 : S)
    have he : 2*(2*(3*(traceFrobX W)^2+2*ι₀ W.a₂*traceFrobX W+ι₀ W.a₄-ι₀ W.a₁*traceFrobY W)
        + ι₀ W.a₁*Y) = 12*X^2-ι₀ A := by
      simp only [A,X,Y,b₄,map_sub,map_add,map_mul,map_pow,map_ofNat]
      linear_combination -2*traceFrobX W * h
    rw [← he]
    dsimp only [Y]
    rw [map_add,map_add,Derivation.leibniz,Derivation.leibniz,h₂,trace_affine_omega_dy,
      trace_affine_omega_dx,Derivation.map_algebraMap,Derivation.map_algebraMap]
    module

end Q484.Crystal

