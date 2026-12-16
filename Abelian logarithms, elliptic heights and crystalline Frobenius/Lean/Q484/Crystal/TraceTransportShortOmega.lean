import Q484.Crystal.TraceTransportShortCancel
import Q484.Crystal.TraceTransportAffineDelta

namespace Q484.Crystal
open KaehlerDifferential
set_option maxHeartbeats 2000000

private theorem short_pull_cancel {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    (a b X Y : B) (ha : a^2 = 0) (hab : a*b = 0) (hb : b^2 = 0) (u v : M)
    (h : ((1-3*a-3*b*X)*Y) • u = ((1-2*a-4*b*X)*Y) • v) :
    Y • u = Y • ((1+a-b*X) • v) := by
  have left : (1+3*a+3*b*X)*(1-3*a-3*b*X) = 1 := by
    linear_combination -9 * ha - 18 * X * hab - 9 * X^2 * hb
  have right : (1+3*a+3*b*X)*(1-2*a-4*b*X) = 1+a-b*X := by
    linear_combination -6 * ha - 18 * X * hab - 12 * X^2 * hb
  have e := congrArg (fun z : M => (1+3*a+3*b*X) • z) h
  simp only [← mul_smul,← mul_assoc,left,right,one_mul] at e
  rw [← mul_smul,mul_comm Y]
  exact e

variable {S : Type*} [CommRing S] [Algebra ℚ S]
    (A W : WeierstrassCurve.Affine S) [A.IsElliptic] [W.IsElliptic]
local notation "ι" => algebraMap S A.CoordinateRing
local notation "ι'" => algebraMap S W.CoordinateRing

theorem trace_transport_short_omega (f : W.CoordinateRing →ₐ[S] A.CoordinateRing)
    (c c' α β t : S) (ha : α^2 = 0) (hab : α*β = 0) (hb : β^2 = 0)
    (hx : f (traceFrobX W + ι' c') = (traceFrobX A + ι c) -
      2*ι β*(traceFrobX A + ι c)^2 - 2*ι α*(traceFrobX A + ι c) + ι t)
    (hy : f (2*traceFrobY W + ι' W.a₁*traceFrobX W + ι' W.a₃) =
      (1-3*ι α-3*ι β*(traceFrobX A + ι c)) *
      (2*traceFrobY A + ι A.a₁*traceFrobX A + ι A.a₃)) :
    pdPull f (traceAffineOmega W) = (1+ι α-ι β*(traceFrobX A + ι c)) • traceAffineOmega A := by
  apply trace_transport_short_cancel A
  apply short_pull_cancel (ι α) (ι β) (traceFrobX A + ι c) _
    (by rw [← map_pow,ha,map_zero]) (by rw [← map_mul,hab,map_zero])
    (by rw [← map_pow,hb,map_zero])
  have h₂ : D S A.CoordinateRing 2 = 0 := by
    simpa only [map_ofNat] using (D S A.CoordinateRing).map_algebraMap (2 : S)
  have dx : D S W.CoordinateRing (traceFrobX W + ι' c') =
      (2*traceFrobY W + ι' W.a₁*traceFrobX W + ι' W.a₃) • traceAffineOmega W := by
    rw [map_add,Derivation.map_algebraMap,add_zero,trace_affine_omega_dx]
  rw [← hy,← pdPull_smul,← dx,pdPull_D,hx]
  simp only [map_add,map_sub,pow_two,Derivation.leibniz,Derivation.map_algebraMap,
    h₂,trace_affine_omega_dx,smul_zero,zero_add,add_zero]
  module

end Q484.Crystal
