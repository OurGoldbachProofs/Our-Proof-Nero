import Q484.Crystal.Chart
import Q484.Crystal.Fourth

namespace Q484.Crystal

open Polynomial

private theorem span_replace {R : Type*} [CommRing R] (f l z : R) :
    Ideal.span {f, l} = Ideal.span {z * l - f, l} := by
  have incl (a b : R) (h : a = z * l - b) : Ideal.span {a,l} ≤ Ideal.span {b,l} := by
    apply Ideal.span_le.mpr
    intro x hx
    have hb : b ∈ Ideal.span {b,l} := Ideal.subset_span (by simp)
    have hl : l ∈ Ideal.span {b,l} := Ideal.subset_span (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [h]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hl) hb
    · exact hl
  exact le_antisymm (incl _ _ (by ring)) (incl _ _ rfl)

def HasTraceDetIdeal {R K : Type*} [CommRing R] [CommRing K]
    (i : R →+* K) (w : K) (z x y t d : R) : Prop :=
  RingHom.ker (eval₂RingHom i w) = Ideal.span {C z * X - C x * C y - C d, C z + X - C t}

theorem restoreTraceDet {R K : Type*} [CommRing R] [CommRing K]
    (i : R →+* K) (w : K) (z x y t d : R) (hw : i (t-z) = w)
    (hk : RingHom.ker i = Ideal.span {x*y - (z*(t-z)-d)}) :
    HasTraceDetIdeal i w z x y t d := by
  unfold HasTraceDetIdeal
  rw [← hw, fourth_kernel i _ _ hk, span_replace _ _ (C z)]
  simp only [map_sub, map_mul]
  apply congrArg₂ (fun f g : R[X] => Ideal.span {f,g}) <;> ring

/-- Coordinates in the iterated polynomial ring are adjoined in the order
M₀₀,M₀₁,M₁₀,M₁₁. The two generators are det minus d and trace minus t. -/
theorem trace_det_ideal {F K : Type*} [Field F] [Infinite F] [Field K] [Algebra F K]
    {M : Matrix (Fin 2) (Fin 2) K} (gen : KatzOrbit F M)
    (t d : F) (ht : algebraMap F K t = M.trace) (hd : algebraMap F K d = M.det) :
    HasTraceDetIdeal (eval₂RingHom (chartEval F (M 0 0) (M 0 1)) (M 1 0)) (M 1 1)
      (C (C X)) (C X) X (C (C (C t))) (C (C (C d))) := by
  apply restoreTraceDet
  · simp [chartEval, ht, Matrix.trace, Fin.sum_univ_two]
  · simpa only [map_sub, map_mul] using chart_relation_ideal gen t d ht hd

end Q484.Crystal
