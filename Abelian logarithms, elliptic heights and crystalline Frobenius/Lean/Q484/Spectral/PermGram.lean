import Q484.Spectral.SignGram

namespace Q484.Spectral
open scoped Matrix
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Double counting over the permutations and the chosen input. -/
theorem permEvalSum (f : κ → ℂ) (i : κ) :
    (∑ π : Equiv.Perm κ, f (π i)) * (Fintype.card κ : ℂ) =
      (Fintype.card (Equiv.Perm κ) : ℂ) * ∑ j, f j := by
  have heq (j : κ) : (∑ π : Equiv.Perm κ, f (π i)) =
      ∑ π : Equiv.Perm κ, f (π j) := by
    simpa [Equiv.Perm.mul_apply] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun π : Equiv.Perm κ => f (π j)))
  calc
    _ = ∑ _j : κ, ∑ π : Equiv.Perm κ, f (π i) := by simp [mul_comm]
    _ = ∑ j : κ, ∑ π : Equiv.Perm κ, f (π j) :=
      Finset.sum_congr rfl fun j _ => heq j
    _ = ∑ _π : Equiv.Perm κ, ∑ j, f j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun π _ => Equiv.sum_comp π f
    _ = _ := by simp

/-- Appendix B. The unnormalized sum of signed, permuted Gram matrices
is scalar, with scalar determined by the trace. -/
theorem randomizedGramSum [Fintype ι] (V : Matrix ι κ ℂ) (i j : κ) :
    (∑ π : Equiv.Perm κ, signedGramSum (V.submatrix id π) i j) *
      (Fintype.card κ : ℂ) =
    if i = j then (Fintype.card (κ → Bool) : ℂ) *
      (Fintype.card (Equiv.Perm κ) : ℂ) * (Vᴴ * V).trace else 0 := by
  by_cases hij : i = j
  · subst j
    have diag (π : Equiv.Perm κ) :
        ((V.submatrix id π)ᴴ * V.submatrix id π) i i = (Vᴴ * V) (π i) (π i) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [signedGramSum_eq, if_true, diag, ← Finset.mul_sum, mul_assoc]
    exact congrArg (fun z : ℂ => (Fintype.card (κ → Bool) : ℂ) * z)
      (permEvalSum (fun k => (Vᴴ * V) k k) i)
  · simp [signedGramSum_eq, hij]

end Q484.Spectral
