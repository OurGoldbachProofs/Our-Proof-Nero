import Q484.Crystal.TraceTransportAffineRows
import Q484.Crystal.TraceTransportBasisUDifferential

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
variable {S : Type*} [CommRing S] (W : WeierstrassCurve.Affine S) [W.IsElliptic]
set_option maxHeartbeats 3000000
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "ι₀" => algebraMap S U

private theorem trace_affine_delta_unique {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {a b : A} (cop : IsCoprime a b) {w z : M}
    (hb : b • w = b • z) (ha : (-a) • w = (-a) • z) : w = z := by
  obtain ⟨r,s,h⟩ := cop
  rw [neg_smul,neg_smul,neg_inj] at ha
  calc
    w = (r*a + s*b) • w := by rw [h,one_smul]
    _ = (r*a + s*b) • z := by
      rw [add_smul,add_smul,mul_smul,mul_smul,ha,hb,mul_smul,mul_smul]
    _ = z := by rw [h,one_smul]

theorem trace_transport_affine_delta :
    let Y := 2*traceFrobY W + ι₀ W.a₁*traceFrobX W + ι₀ W.a₃
    ∃ δ : Derivation S U U, δ.liftKaehlerDifferential (traceAffineOmega W) = 1 ∧
      δ (traceFrobX W) = Y ∧
      δ Y = 6*(traceFrobX W)^2 + ι₀ W.b₂*traceFrobX W + ι₀ W.b₄ ∧
      Y^2 = 4*(traceFrobX W)^3 + ι₀ W.b₂*(traceFrobX W)^2 +
        2*ι₀ W.b₄*traceFrobX W + ι₀ W.b₆ := by
  intro Y
  obtain ⟨ω,δ,hx,hy,hω,_⟩ := trace_basis_u_differential_deriv W
  have eq := trace_transport_frob_basis_affine W
  have hw : ω = traceAffineOmega W := by
    apply trace_affine_delta_unique (smooth_partials_coprime _ eq)
    · exact hx.symm.trans (trace_affine_omega_dx W)
    · rw [neg_sub]
      exact hy.symm.trans (trace_affine_omega_dy W)
  rw [hw] at hω
  have dx : δ (traceFrobX W) = Y := by
    rw [← δ.liftKaehlerDifferential_comp_D,trace_affine_omega_dx,map_smul,hω,smul_eq_mul,mul_one]
  have dy : δ (traceFrobY W) =
      3*(traceFrobX W)^2 + 2*ι₀ W.a₂*traceFrobX W + ι₀ W.a₄ - ι₀ W.a₁*traceFrobY W := by
    rw [← δ.liftKaehlerDifferential_comp_D,trace_affine_omega_dy,map_smul,hω,smul_eq_mul,mul_one]
  refine ⟨δ,hω,dx,?_,?_⟩
  · have h₂ : δ 2 = 0 := by
      simpa only [map_ofNat] using δ.map_algebraMap (2 : S)
    dsimp only [Y]
    rw [map_add,map_add,Derivation.leibniz,Derivation.leibniz,h₂,dy,dx,
      Derivation.map_algebraMap,Derivation.map_algebraMap]
    simp only [Y,b₂,b₄,map_add,map_mul,map_pow,map_ofNat,smul_eq_mul]
    ring
  · rw [Affine.equation_iff'] at eq
    simp only [Y,b₂,b₄,b₆,map_add,map_mul,map_pow,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,
      map_a₄,map_a₆] at eq ⊢
    linear_combination 4 * eq

end Q484.Crystal
