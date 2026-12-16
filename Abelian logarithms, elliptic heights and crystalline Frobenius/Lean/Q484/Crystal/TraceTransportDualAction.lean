import Q484.Crystal.TraceTransportFreeCharAction
import Q484.Crystal.TraceTransportDualExtend
import Q484.Crystal.TraceTransportDualResidue

namespace Q484.Crystal
open TrivSqZeroExt
universe u
variable {R : Type u} [CommRing R] [Nontrivial R] {p n : ℕ}
set_option maxHeartbeats 3000000

theorem trace_transport_dual_action (A W : WeierstrassCurve.Affine (DualNumber R))
    [A.IsElliptic] [W.IsElliptic] (g : DividedPowers (Ideal.span {(p:R)}))
    (hp : p.Prime) (hn : (p:R)^n = 0) (r : ℕ)
    (h₁ : W.a₁.fst-A.a₁.fst^(p^r) ∈ Ideal.span {(p:R)})
    (h₂ : W.a₂.fst-A.a₂.fst^(p^r) ∈ Ideal.span {(p:R)})
    (h₃ : W.a₃.fst-A.a₃.fst^(p^r) ∈ Ideal.span {(p:R)})
    (h₄ : W.a₄.fst-A.a₄.fst^(p^r) ∈ Ideal.span {(p:R)})
    (h₆ : W.a₆.fst-A.a₆.fst^(p^r) ∈ Ideal.span {(p:R)}) :
    Nonempty (TraceFrobAction (splitPD g R) (p^n) A W (p^r)) := by
  have nil : (p:DualNumber R)^n = 0 := by
    rw [← map_natCast (algebraMap R (DualNumber R)),← map_pow,hn,map_zero]
  have mem : (p:DualNumber R) ∈ splitIdeal (Ideal.span {(p:R)}) R := by
    change traceDualResidue R p ∈ Ideal.span {(p:R)}
    rw [map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  have coeff (x y : DualNumber R) (e : x.fst-y.fst^(p^r) ∈ Ideal.span {(p:R)}) :
      x-y^(p^r) ∈ splitIdeal (Ideal.span {(p:R)}) R := by
    change traceDualResidue R (x-y^(p^r)) ∈ Ideal.span {(p:R)}
    rw [map_sub,map_pow]
    exact e
  exact trace_transport_free_char_action A W (splitPD g R) (trace_transport_dual_extend p g)
    hp nil mem r (coeff _ _ h₁) (coeff _ _ h₂) (coeff _ _ h₃) (coeff _ _ h₄) (coeff _ _ h₆)

end Q484.Crystal
