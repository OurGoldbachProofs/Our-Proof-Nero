import Q484.Crystal.TraceTransportSmallAnyRows
import Q484.Crystal.TraceTransportAffineIndependent

namespace Q484.Crystal
open KaehlerDifferential
variable {S : Type*} [CommRing S] [Algebra ℚ S]
set_option maxHeartbeats 3500000

private theorem trace_affine_read (A : WeierstrassCurve.Affine S) [A.IsElliptic]
    (u v w z : S) (a b : A.CoordinateRing) (ω : Ω[A.CoordinateRing⁄S])
    (h : ω - (u • traceAffineOmega A + v • ((-traceFrobX A) • traceAffineOmega A)) =
      D S A.CoordinateRing a)
    (g : ω - (w • traceAffineOmega A + z • ((-traceFrobX A) • traceAffineOmega A)) =
      D S A.CoordinateRing b) : u = w ∧ v = z := by
  have e := trace_transport_affine_independent A (u-w) (v-z) (b-a)
    (by rw [map_sub,← h,← g,sub_smul,sub_smul]; abel)
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2⟩

theorem trace_transport_small_read {A W : WeierstrassCurve.Affine S}
    [A.IsElliptic] [W.IsElliptic] {ε : S} (P : TraceSmallAction ε A W)
    (i : TraceFrobU (Ideal.span {ε}) A W 1) (M : Matrix (Fin 2) (Fin 2) S)
    (a b : A.CoordinateRing)
    (ha : pdPull (P.cover.left.f i) (traceAffineOmega W) -
        (M 0 0 • traceAffineOmega A +
         M 0 1 • ((-traceFrobX A) • traceAffineOmega A)) = D S A.CoordinateRing a)
    (hb : pdPull (P.cover.left.f i) ((-traceFrobX W) • traceAffineOmega W) -
        (M 1 0 • traceAffineOmega A +
         M 1 1 • ((-traceFrobX A) • traceAffineOmega A)) = D S A.CoordinateRing b) :
    P.matrix = M := by
  obtain ⟨r,s,hr,hs⟩ := trace_small_any_rows P i
  obtain ⟨h₀,h₁⟩ := trace_affine_read A _ _ _ _ _ _ _ hr ha
  obtain ⟨h₂,h₃⟩ := trace_affine_read A _ _ _ _ _ _ _ hs hb
  ext j k
  fin_cases j <;> fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end Q484.Crystal
