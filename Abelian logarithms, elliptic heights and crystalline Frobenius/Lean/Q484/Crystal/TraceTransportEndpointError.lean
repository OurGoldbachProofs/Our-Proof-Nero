import Mathlib

namespace Q484.Crystal

theorem trace_transport_endpoint_error {R K n : Type*} [CommRing R] [NormedField K]
    [Fintype n] [DecidableEq n] (p m : ℕ) (C B : Matrix n n R)
    (hC : C.map (Ideal.Quotient.mk (Ideal.span {(p : R)} ^ m)) = 1)
    (ι : R →+* K) (hι : ∀ x, ‖ι x‖ ≤ 1) (i j : n) :
    ∃ a : K, ‖a‖ ≤ 1 ∧ ((C*B).map ι - B.map ι) i j = ι (p : R)^m * a := by
  let π := Ideal.Quotient.mk (Ideal.span {(p : R)} ^ m)
  have e : (C*B).map π = B.map π := by
    rw [Matrix.map_mul,show C.map π = 1 from hC,one_mul]
  have eq : π ((C*B) i j) = π (B i j) := congrArg (fun M => M i j) e
  have h : (C*B) i j - B i j ∈ Ideal.span {(p : R)} ^ m := Ideal.Quotient.eq.mp eq
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨x,hx⟩ := h
  refine ⟨ι x,hι x,?_⟩
  change ι ((C*B) i j) - ι (B i j) = _
  rw [← map_sub,hx,map_mul,map_pow]

end Q484.Crystal
