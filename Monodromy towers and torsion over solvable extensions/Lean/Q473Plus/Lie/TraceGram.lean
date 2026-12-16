import Q473Plus.Lie.TraceRank

namespace Q473Plus.Lie.Primes

variable {N I K : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I] [Field K]

theorem traceBases_of_inverse
    (E : Subalgebra K (Matrix N N K)) (e : I → Matrix N N K)
    (he : ∀ t, e t ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : I → K, a = ∑ t, c t • e t)
    (G B : Matrix I I K) (hg : ∀ i j, G i j = (e i * e j).trace)
    (hleft : B * G = 1) (hright : G * B = 1) :
    TraceBases E e (fun t => ∑ j, B t j • e j) := by
  let dual : I → Matrix N N K := fun t => ∑ j, B t j • e j
  have hp (s t : I) : (e s * dual t).trace = if t = s then 1 else 0 := by
    rw [Matrix.trace_mul_comm]
    have h := congrArg (fun M : Matrix I I K => M t s) hleft
    simpa only [dual, Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Matrix.mul_apply, Matrix.one_apply, hg] using h
  have hb (s : I) (i j : N) : ∑ t, (e s * e t).trace * dual t i j = e s i j := by
    simp only [dual, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k, (G * B) s k * e k i j := by
        simp only [Matrix.mul_apply, hg, Finset.sum_mul, mul_assoc]
      _ = e s i j := by simp [hright, Matrix.one_apply]
  refine ⟨he, ?_, ?_, ?_⟩
  · intro t
    exact E.sum_mem fun j _ => E.smul_mem (he j) _
  · intro a ha i j
    obtain ⟨c, rfl⟩ := hspan a ha
    change ∑ t, ((∑ s, c s • e s) * dual t).trace * e t i j = _
    simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, hp, Matrix.sum_apply, Matrix.smul_apply]
    simp
  · intro a ha i j
    obtain ⟨c, rfl⟩ := hspan a ha
    change ∑ t, ((∑ s, c s • e s) * e t).trace * dual t i j = _
    simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum, hb s]

end Q473Plus.Lie.Primes
