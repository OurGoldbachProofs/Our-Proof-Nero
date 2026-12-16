import Q484.Crystal.TraceTransportSmallRead

namespace Q484.Crystal
open KaehlerDifferential
set_option maxHeartbeats 3500000
variable {S : Type*} [CommRing S] [Algebra ℚ S]

private theorem trace_short_row {U : Type*} [CommRing U] (x c c' α β t k h A : U)
    (nil : (-2*β*(x+c)^2-2*α*(x+c)+t-(c'-c))*(α-β*(x+c)) = 0)
    (hk : 4*k=β) (hh : 4*h=t) (ha : 3*h=A*k) :
    -((x+c)-2*β*(x+c)^2-2*α*(x+c)+t-c')*(1+α-β*(x+c)) -
      ((c'-c+2*α*c-β*c^2-h)+(1-α+β*c)*(-x)) =
        k*(12*(x+c)^2-A) := by
  linear_combination -nil - 3*(x+c)^2*hk + hh - ha

theorem trace_transport_short_read {E W : WeierstrassCurve.Affine S}
    [E.IsElliptic] [W.IsElliptic] {ε : S} (P : TraceSmallAction ε E W)
    (i : TraceFrobU (Ideal.span {ε}) E W 1)
    (c c' α β t k h A : S) (hk : 4*k=β) (hh : 4*h=t) (ha : 3*h=A*k)
    (Y : E.CoordinateRing) :
    let f := P.cover.left.f i
    let ι := algebraMap S E.CoordinateRing
    let X := traceFrobX E + ι c
    (-2*ι β*X^2-2*ι α*X+ι t-(ι c'-ι c))*(ι α-ι β*X)=0 →
    f (traceFrobX W) = X-2*ι β*X^2-2*ι α*X+ι t-ι c' →
    pdPull f (traceAffineOmega W) = (1+ι α-ι β*X) • traceAffineOmega E →
    (2 : E.CoordinateRing) • D S E.CoordinateRing Y =
      (12*X^2-ι A) • traceAffineOmega E →
    P.matrix = !![1+α-β*c, β; c'-c+2*α*c-β*c^2-h, 1-α+β*c] := by
  intro f ι X nil hx hω hy
  have h₂ : D S E.CoordinateRing 2 = 0 := by
    simpa only [map_ofNat] using (D S E.CoordinateRing).map_algebraMap (2 : S)
  have dk (b : E.CoordinateRing) : D S E.CoordinateRing (k • b) = k • D S E.CoordinateRing b :=
    (D S E.CoordinateRing).toLinearMap.map_smul k b
  refine trace_transport_small_read P i _ 0 (k • ((2 : E.CoordinateRing)*Y)) ?_ ?_
  · change pdPull f _ - ((1+α-β*c) • traceAffineOmega E +
        β • ((-traceFrobX E) • traceAffineOmega E)) = _
    rw [hω,map_zero,sub_eq_zero,← algebraMap_smul E.CoordinateRing (1+α-β*c),
      ← algebraMap_smul E.CoordinateRing β,← mul_smul,← add_smul]
    congr 1
    dsimp only [X,ι]
    simp only [map_sub,map_mul,map_one,map_add]
    ring
  · change pdPull f _ - ((c'-c+2*α*c-β*c^2-h) • traceAffineOmega E +
        (1-α+β*c) • ((-traceFrobX E) • traceAffineOmega E)) = _
    rw [pdPull_smul,map_neg,hx,hω,← mul_smul,← algebraMap_smul E.CoordinateRing
      (c'-c+2*α*c-β*c^2-h),← algebraMap_smul E.CoordinateRing (1-α+β*c),
      ← mul_smul,← add_smul,← sub_smul,dk,Derivation.leibniz,
      h₂,smul_zero,add_zero,hy,← algebraMap_smul E.CoordinateRing k,← mul_smul]
    congr 1
    simp only [map_sub,map_add,map_mul,map_ofNat,map_one,map_pow]
    exact trace_short_row _ _ _ _ _ _ _ _ _ nil
      (by simpa only [map_mul,map_ofNat] using congrArg ι hk) (by simpa only [map_mul,map_ofNat] using congrArg ι hh)
      (by simpa only [map_mul,map_ofNat] using congrArg ι ha)

end Q484.Crystal


