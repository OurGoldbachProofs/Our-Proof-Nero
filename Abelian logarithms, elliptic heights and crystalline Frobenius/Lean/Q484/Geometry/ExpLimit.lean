import Q484.Geometry.Limit

namespace Q484.Geometry
open Filter Topology

variable {G K V : Type*} [AddCommGroup G] [NontriviallyNormedField K]
  [CharZero K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Along each ray in the Lie algebra the differential of the parameter
chart gives the normalized logarithm. The ray only uses multiples of
one point in the subgroup where the exponential inverts the logarithm. -/
theorem parameterLimit_of_exp (p : ℕ) (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (U : AddSubgroup G) (E : V → G) (L : G →+ V) (t : G → V)
    (hinv : ∀ y ∈ U, E (L y) = y)
    (hd : HasFDerivAt (t ∘ E) (ContinuousLinearMap.id K V) 0)
    (hz : t (E 0) = 0) (x : G) (hx : ∃ n : ℕ, 0 < n ∧ n • x ∈ U) :
    ParameterLimit (K := K) p t x (L x) := by
  obtain ⟨n, hn, hu⟩ := hx
  apply parameterLimit_of_curve p hp hc t x (L x) n hn
  intro m _
  let v := (m * n) • L x
  refine ⟨(t ∘ E) ∘ (fun z : K => z • v), by simpa using hz, ?_, ?_⟩
  · have hline : HasDerivAt (fun z : K => z • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : K)).smul_const v
    have hd' : HasFDerivAt (t ∘ E) (ContinuousLinearMap.id K V) ((0 : K) • v) :=
      by simpa using hd
    exact hd'.comp_hasDerivAt (0 : K) hline
  · apply Eventually.of_forall
    intro k
    have hmem : (p ^ k) • ((m * n) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hu m) (p ^ k)
    change t (E (((p : K) ^ k) • ((m * n) • L x))) = _
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul,
      hinv _ hmem]

end Q484.Geometry
