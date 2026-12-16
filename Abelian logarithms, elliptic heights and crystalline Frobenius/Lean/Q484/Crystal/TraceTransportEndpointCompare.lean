import Q484.Crystal.TraceTransportRelated
import Q484.Crystal.TraceTransportCompleteId
import Q484.Crystal.TraceTransportEndpointError

namespace Q484.Crystal
open Filter
variable {R K : Type*} [CommRing R] [NormedField K] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 5500000
local notation "J" => Ideal.span {(p:R)}

theorem trace_transport_endpoint_compare (A : ℕ → WeierstrassCurve.Affine R)
    [∀ i, (A i).IsElliptic] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (h : ∀ i, TraceFrobRelated p r (A i) (A (i+1)))
    (k : TraceFrobRelated p r W W)
    (ι : R →+* K) (hι : ∀ x, ‖ι x‖ ≤ 1)
    (N : ℕ) (near : ∀ n ≥ N, TraceFrobRelated p 0 (A n) W)
    (m : ℕ → ℕ) (pos : ∀ᶠ n in atTop, 0 < m n)
    (close : ∀ᶠ n in atTop, W.map (Ideal.Quotient.mk (J^(m n))) =
      (A n).map (Ideal.Quotient.mk (J^(m n)))) :
    ∃ E : ℕ → Matrix (Fin 2) (Fin 2) K,
      (∀ n ≥ N, ∃ l : TraceFrobRelated p (r*n) (A 0) W, E n = (l.matrix hu).map ι) ∧
      (∀ n ≥ N, E (n+1) = (k.matrix hu).map ι * E n) ∧
      ∀ᶠ n in atTop, ∀ i j, ∃ a : K, ‖a‖ ≤ 1 ∧
        (E n - (frobeniusProduct (fun i => (h i).matrix hu) n).map ι) i j =
        ι (p:R)^(m n)*a := by
  choose l prod using trace_transport_related_iterate A hu h
  have rel (n : ℕ) (hn : n ≥ N) : TraceFrobRelated p (r*n) (A 0) W :=
    (l n).trans (near n hn)
  let E := fun n : ℕ => if hn : n ≥ N then ((rel n hn).matrix hu).map ι else 0
  refine ⟨E,fun n hn => ⟨rel n hn,dif_pos hn⟩,?_,?_⟩
  · intro n hn
    have hs : n+1 ≥ N := by omega
    rw [show E (n+1) = _ from dif_pos hs,show E n = _ from dif_pos hn,
      (rel n hn).compose k (rel (n+1) hs) hu (Nat.mul_succ r n),Matrix.map_mul]
  · filter_upwards [eventually_ge_atTop N,pos,close] with n hn hp he
    let b := near n hn
    have id : (b.matrix hu).map (Ideal.Quotient.mk (J^(m n))) = 1 := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [hs] at he ⊢
      exact trace_complete_frob_id_of_eq (A n) W hu b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 s he
    rw [show E n = _ from dif_pos hn,(l n).compose b (rel n hn) hu (Nat.add_zero _).symm,
      ← prod n]
    exact trace_transport_endpoint_error p (m n) (b.matrix hu) ((l n).matrix hu) id ι hι

end Q484.Crystal
