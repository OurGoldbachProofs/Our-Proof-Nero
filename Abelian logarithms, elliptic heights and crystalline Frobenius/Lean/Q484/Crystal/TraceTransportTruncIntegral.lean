import Q484.Crystal.PDNonlinear

namespace Q484.Crystal
open Polynomial
variable {R : Type*} [CommRing R] {I : Ideal R} (h : DividedPowers I)
  {N : ℕ} (pos : 0 < N) (hN : (N : R) = 0)

include pos hN in
theorem trace_pd_trunc_zero (s : R) (P Q : R[X])
    (eq : AdjoinRoot.mk (X^N : R[X]) P = AdjoinRoot.mk (X^N : R[X]) Q) :
    pdAtZero h s P = pdAtZero h s Q := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  obtain ⟨G,hG⟩ := AdjoinRoot.mk_eq_zero.mp ((map_sub _ P Q).trans (sub_eq_zero.mpr eq) :
    AdjoinRoot.mk (X^N : R[X]) (P-Q) = 0)
  cases N with
  | zero => omega
  | succ n =>
    rw [hG, ← pdWeighted_mul]
    rw [Nat.cast_succ] at hN
    rw [hN,zero_mul]

theorem trace_pd_between {s t : R} (hs : s ∈ I) (ht : t ∈ I) (P : R[X]) :
    pdEvaluate h (t-s) (pdIntegral s P) = pdAtZero h t P - pdAtZero h s P := by
  have e := pdIntegral_triangle h hs (I.sub_mem ht hs) 0 P
  rw [zero_add,show s+(t-s)=t by abel] at e
  change _ = pdEvaluate h t (pdIntegral 0 P) - pdEvaluate h s (pdIntegral 0 P)
  rw [e]
  abel

include pos hN in
theorem trace_pd_trunc_between {s t : R} (hs : s ∈ I) (ht : t ∈ I) (P Q : R[X])
    (eq : AdjoinRoot.mk (X^N : R[X]) P = AdjoinRoot.mk (X^N : R[X]) Q) :
    pdEvaluate h (t-s) (pdIntegral s P) = pdEvaluate h (t-s) (pdIntegral s Q) := by
  rw [trace_pd_between h hs ht,trace_pd_between h hs ht,
    trace_pd_trunc_zero h pos hN t P Q eq,trace_pd_trunc_zero h pos hN s P Q eq]

include pos hN in
theorem trace_pd_trunc_comp {s t : R} (hs : s ∈ I) (ht : t ∈ I)
    (P Q G : R[X])
    (eq : AdjoinRoot.mk (X^N : R[X]) P =
      AdjoinRoot.mk (X^N : R[X]) (Q.comp G * derivative G)) :
    pdEvaluate h (t-s) (pdIntegral s P) =
      pdEvaluate h (G.eval t - G.eval s) (pdIntegral (G.eval s) Q) := by
  rw [trace_pd_trunc_between h pos hN hs ht P _ eq,
    pdIntegral_comp h (I.sub_mem ht hs) s Q G,show s+(t-s)=t by abel]

include pos hN in
theorem trace_pd_trunc_exact {s t : R} (hs : s ∈ I) (ht : t ∈ I)
    (P G : R[X])
    (eq : AdjoinRoot.mk (X^N : R[X]) P = AdjoinRoot.mk (X^N : R[X]) (derivative G)) :
    pdEvaluate h (t-s) (pdIntegral s P) = G.eval t - G.eval s := by
  rw [trace_pd_trunc_between h pos hN hs ht P _ eq,
    pd_exact h (I.sub_mem ht hs),show s+(t-s)=t by abel]

end Q484.Crystal
