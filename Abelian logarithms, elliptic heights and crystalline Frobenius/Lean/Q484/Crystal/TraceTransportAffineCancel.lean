import Q484.Crystal.TraceTransportAffineExpansion
import Q484.Crystal.TraceTransportAffineDelta

namespace Q484.Crystal
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]

private theorem trace_cancel_cubic (a b c : S) (Q : S[X])
    (h : (4*X^3+C a*X^2+C b*X+C c)*Q = 0) : Q = 0 := by
  have h₁ : Q.coeff (Q.natDegree+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₂ : Q.coeff (Q.natDegree+2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₃ : Q.coeff (Q.natDegree+3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have x₁ : (X*Q).coeff (Q.natDegree+3) = Q.coeff (Q.natDegree+2) :=
    coeff_X_mul Q (Q.natDegree+2)
  have x₂ : (X^2*Q).coeff (Q.natDegree+3) = Q.coeff (Q.natDegree+1) := by
    rw [show Q.natDegree+3 = (Q.natDegree+1)+2 by omega,coeff_X_pow_mul]
  have ht := congrArg (fun P : S[X] => P.coeff (Q.natDegree+3)) h
  have hu : IsUnit (4 : S) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (4:ℚ) ≠ 0)).map (algebraMap ℚ S)
  apply leadingCoeff_eq_zero.mp
  apply hu.mul_right_eq_zero.mp
  simpa only [add_mul,mul_assoc,coeff_add,coeff_ofNat_mul,coeff_C_mul,
    x₁,x₂,coeff_X_pow_mul,h₁,h₂,h₃,leadingCoeff,mul_zero,add_zero,coeff_zero] using ht

variable (W : WeierstrassCurve.Affine S) [W.IsElliptic]
local notation "ι₀" => algebraMap S W.CoordinateRing

set_option maxHeartbeats 1600000 in
theorem trace_transport_affine_cancel (a b : W.CoordinateRing)
    (h : (2*traceFrobY W+ι₀ W.a₁*traceFrobX W+ι₀ W.a₃)*a =
      (2*traceFrobY W+ι₀ W.a₁*traceFrobX W+ι₀ W.a₃)*b) : a = b := by
  let Y := 2*traceFrobY W+ι₀ W.a₁*traceFrobX W+ι₀ W.a₃
  obtain ⟨_,_,_,_,sqY⟩ := trace_transport_affine_delta W
  let F : S[X] := 4*X^3+C W.b₂*X^2+C (2*W.b₄)*X+C W.b₆
  have he : aeval (traceFrobX W) F = Y^2 := by
    simpa only [F,Y,map_add,map_mul,map_ofNat,map_pow,aeval_X,aeval_C] using sqY.symm
  obtain ⟨P,Q,hpq⟩ := trace_transport_affine_expansion W (a-b)
  have hz : Y*(a-b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr h
  have hdet : aeval (traceFrobX W) (F*Q) + Y * aeval (traceFrobX W) P = 0 := by
    rw [map_mul,he,sq,mul_assoc,add_comm,← mul_add]
    rw [hpq] at hz
    exact hz
  obtain ⟨hf,hp⟩ := trace_transport_affine_detect W (F*Q) P hdet
  have hq := trace_cancel_cubic W.b₂ (2*W.b₄) W.b₆ Q hf
  exact sub_eq_zero.mp (by rw [hpq,hp,hq,map_zero,mul_zero,add_zero])

end Q484.Crystal

