import Q484.Crystal.TraceTransportDualAction

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] [Nontrivial R] {p n : ℕ}
set_option maxHeartbeats 3000000

theorem trace_transport_dual_lift (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (g : DividedPowers (Ideal.span {(p:R)}))
    (hp : p.Prime) (hn : (p:R)^n = 0) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ Ideal.span {(p:R)})
    (h₂ : W.a₂-A.a₂^(p^r) ∈ Ideal.span {(p:R)})
    (h₃ : W.a₃-A.a₃^(p^r) ∈ Ideal.span {(p:R)})
    (h₄ : W.a₄-A.a₄^(p^r) ∈ Ideal.span {(p:R)})
    (h₆ : W.a₆-A.a₆^(p^r) ∈ Ideal.span {(p:R)})
    (u v : R →+* DualNumber R) (hu : ∀ x, (u x).fst = x) (hv : ∀ x, (v x).fst = x) :
    Nonempty (TraceFrobAction (splitPD g R) (p^n) (A.map u) (W.map v) (p^r)) := by
  apply trace_transport_dual_action (A.map u) (W.map v) g hp hn r
  · simpa only [Affine.map,map_a₁,hu,hv] using h₁
  · simpa only [Affine.map,map_a₂,hu,hv] using h₂
  · simpa only [Affine.map,map_a₃,hu,hv] using h₃
  · simpa only [Affine.map,map_a₄,hu,hv] using h₄
  · simpa only [Affine.map,map_a₆,hu,hv] using h₆

theorem trace_transport_dual_identity (A : WeierstrassCurve.Affine R)
    [A.IsElliptic] (g : DividedPowers (Ideal.span {(p:R)}))
    (hp : p.Prime) (hn : (p:R)^n = 0)
    (u v : R →+* DualNumber R) (hu : ∀ x, (u x).fst = x) (hv : ∀ x, (v x).fst = x) :
    Nonempty (TraceFrobAction (splitPD g R) (p^n) (A.map u) (A.map v) 1) := by
  have h (x : R) : x-x^(p^0) ∈ Ideal.span {(p:R)} := by simp
  simpa only [pow_zero] using trace_transport_dual_lift A A g hp hn 0
    (h _) (h _) (h _) (h _) (h _) u v hu hv

end Q484.Crystal
