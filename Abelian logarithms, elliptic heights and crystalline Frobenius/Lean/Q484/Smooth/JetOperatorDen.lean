import Q484.Smooth.JetDescent
import Q484.Smooth.JetCoefficients

namespace Q484.Smooth
open Q484.Compression MvPolynomial
open scoped Kronecker

variable {K σ α R : Type*} [Field K] {d : ℕ}

theorem jetPartialWord_mem (S : Subring K) (J : ℕ) (w : List (Fin d))
    (x y : JetIndex d J) : (w.map (jetPartial K J)).prod x y ∈ S := by
  induction w generalizing x with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    split
    · exact S.one_mem
    · exact S.zero_mem
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply S.sum_mem
    intro z _
    apply S.mul_mem _ (ih z)
    rw [jetPartial, Matrix.of_apply]
    split
    · have hnat (n : ℕ) : (n : K) ∈ S := by
        induction n with
        | zero => simpa using S.zero_mem
        | succ n hn => simpa using S.add_mem hn S.one_mem
      exact hnat _
    · exact S.zero_mem

variable [Fintype σ] [DecidableEq σ]

theorem retainedPhaseK_den (S : Subring K) (full : Finset σ) (m L : ℕ)
    (v : σ → K) (c : K) (hv : ∀ j, c * v j ∈ S)
    (x y : RetainedBox full m L) : c * retainedPhaseK full m L v x y ∈ S := by
  rw [retainedPhaseK, Matrix.of_apply, Finset.sum_mul, coeff_sum, Finset.mul_sum]
  apply S.sum_mem
  intro i _
  rw [mul_assoc, coeff_C_mul, ← mul_assoc]
  apply S.mul_mem (hv i)
  rw [coeff_X_mul']
  split
  · rw [coeff_monomial]
    split
    · exact S.one_mem
    · exact S.zero_mem
  · exact S.zero_mem

variable [Fintype α] [Fintype R]

set_option maxHeartbeats 1000000 in
theorem jetOperatorDen (B : Type*) [DecidableEq B] (full : Finset σ) (m L J : ℕ)
    (v : α → σ → K) (w : α → R → List (Fin d)) (c : K)
    (hv : ∀ i j, c * v i j ∈ (integralClosure ℤ K).toSubring)
    (x y : (RetainedBox full m L × B) × (R → JetIndex d J)) :
    c * (∑ i, (retainedPhaseK full m L (v i) ⊗ₖ (1 : Matrix B B K)) ⊗ₖ
      tensorJetWord K J (w i)) x y ∈ (integralClosure ℤ K).toSubring := by
  let S := (integralClosure ℤ K).toSubring
  rw [Matrix.sum_apply, Finset.mul_sum]
  apply S.sum_mem
  intro i _
  rw [Matrix.kronecker_apply, Matrix.kronecker_apply, ← mul_assoc, ← mul_assoc]
  apply S.mul_mem
  · apply S.mul_mem (retainedPhaseK_den S full m L (v i) c (hv i) _ _)
    rw [Matrix.one_apply]
    split
    · exact S.one_mem
    · exact S.zero_mem
  · rw [tensorJetWord, Matrix.of_apply]
    exact S.prod_mem (fun r _ => jetPartialWord_mem S J (w i r) _ _)

end Q484.Smooth
