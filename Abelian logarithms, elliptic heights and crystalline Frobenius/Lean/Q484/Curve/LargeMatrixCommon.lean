import Q484.Curve.UnequalQuotients

namespace Q484.Curve
open Module

set_option maxHeartbeats 900000 in
theorem largeMatrixCommon
    {D E M I : Type*} [DivisionRing D] [Algebra ℚ D] [Ring E] [Algebra ℚ E]
    [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] [Module E M]
    [Nonempty I] {g n : ℕ} [NeZero n] {a : I → ℕ}
    (inc : D →ₐ[ℚ] E) (r : I → E →ₐ[ℚ] Matrix (Fin n) (Fin n) ℂ)
    (π : ∀ i, M →ₗ[ℚ] Matrix (Fin n) (Fin (a i)) ℂ)
    (act : ∀ i u x, π i (u • x) = r i u * π i x)
    (hm : finrank ℚ M = 2*g)
    (large : ∀ i, (r i).range = ((r i).comp inc).range ∧
      g < finrank ℚ (LinearMap.range (π i))) (u : E) :
    ∃ d : D, ∀ i, r i u = r i (inc d) := by
  have reps (i : I) : ∃ d : D, r i u = r i (inc d) := by
    have hu : r i u ∈ (r i).range := ⟨u,rfl⟩
    rw [(large i).1] at hu
    obtain ⟨d,hd⟩ := hu
    exact ⟨d,hd.symm⟩
  have sur (i : I) : Function.Surjective (π i).rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have zero (i : I) (e : E) (he : r i e = 0) (x : M) :
      (π i).rangeRestrict (e • x) = 0 := by
    apply Subtype.ext
    change π i (e • x) = 0
    rw [act,he,Matrix.zero_mul]
  have one (i : I) (e : E) (he : r i e = 1) (x : M) :
      (π i).rangeRestrict (e • x) = (π i).rangeRestrict x := by
    apply Subtype.ext
    change π i (e • x) = π i x
    rw [act,he,Matrix.one_mul]
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨d,hd⟩ := reps j
  refine ⟨d,fun i => ?_⟩
  obtain ⟨c,hc⟩ := reps i
  have eq := large_blocks_common_coefficient inc (r i) (r j)
    (π i).rangeRestrict (π j).rangeRestrict (sur i) (sur j)
    (zero i) (one j) hm (large i).2 (large j).2 u c d hc hd
  exact eq ▸ hc

end Q484.Curve
