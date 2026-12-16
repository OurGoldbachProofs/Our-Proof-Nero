import Q484.Crystal.TraceTransportCompleteComp
import Q484.Crystal.TraceTransportCurveCongr
import Q484.Crystal.TraceTransportMatrixIterate

namespace Q484.Crystal
variable {R : Type*} [CommRing R] {p r s : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
set_option maxHeartbeats 5500000

noncomputable def TraceFrobRelated.matrix (h : TraceFrobRelated p r A W)
    (hu : ¬ IsUnit (p:R)) : Matrix (Fin 2) (Fin 2) R :=
  traceCompleteFrob A W hu r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem TraceFrobRelated.compose (h : TraceFrobRelated p r A B)
    (k : TraceFrobRelated p s B W) {t : ℕ} (l : TraceFrobRelated p t A W)
    (hu : ¬ IsUnit (p:R)) (he : t = r+s) :
    l.matrix hu = k.matrix hu * h.matrix hu := by
  subst t
  exact trace_complete_frob_comp A B W hu r s
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
    l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2

theorem TraceFrobRelated.identity {t : ℕ} (h : TraceFrobRelated p t A A)
    (hu : ¬ IsUnit (p:R)) (ht : t = 0) :
    h.matrix hu = 1 := by
  subst t
  apply (trace_transport_complete_frob A A hu 0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).unique
  · exact trace_complete_frob_reduce A A hu 0 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · intro n N P
    rw [P.matrix_id_eq (pow_zero p)]
    apply Matrix.ext
    intro i j
    by_cases e : i = j <;> simp [Matrix.one_apply,e]

theorem trace_transport_related_iterate (C : ℕ → WeierstrassCurve.Affine R)
    [∀ i, (C i).IsElliptic] (hu : ¬ IsUnit (p:R))
    (h : ∀ i, TraceFrobRelated p r (C i) (C (i+1))) (n : ℕ) :
    ∃ l : TraceFrobRelated p (r*n) (C 0) (C n),
      l.matrix hu = frobeniusProduct (fun i => (h i).matrix hu) n := by
  induction n with
  | zero =>
    have l : TraceFrobRelated p (r*0) (C 0) (C 0) := by
      rw [Nat.mul_zero]
      exact TraceFrobRelated.refl p _
    exact ⟨l,l.identity hu (Nat.mul_zero r)⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    have l : TraceFrobRelated p (r*(n+1)) (C 0) (C (n+1)) := by
      rw [Nat.mul_succ]
      exact k.trans (h n)
    exact ⟨l,by rw [k.compose (h n) l hu (Nat.mul_succ r n),hk,frobeniusProduct]⟩

end Q484.Crystal
