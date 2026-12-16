import Mathlib

namespace Q484.Spectral
open scoped Matrix

variable {ι κ : Type*}

/-- Appendix B, node matrix with independent input signs. -/
def signedColumns (V : Matrix ι κ ℂ) (σ : κ → Bool) : Matrix ι κ ℂ :=
  Matrix.of fun a i => if σ i then -V a i else V a i

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

noncomputable def signedGramSum (V : Matrix ι κ ℂ) (i j : κ) : ℂ :=
  ∑ σ : κ → Bool, ((signedColumns V σ)ᴴ * signedColumns V σ) i j

private def flipInputSign (i : κ) : Equiv.Perm (κ → Bool) where
  toFun σ k := if k = i then !(σ k) else σ k
  invFun σ k := if k = i then !(σ k) else σ k
  left_inv σ := by funext k; by_cases h : k = i <;> simp [h]
  right_inv σ := by funext k; by_cases h : k = i <;> simp [h]

/-- The off-diagonal entries cancel in pairs. Each diagonal entry is unchanged. -/
theorem signedGramSum_eq (V : Matrix ι κ ℂ) (i j : κ) :
    signedGramSum V i j =
      if i = j then (Fintype.card (κ → Bool) : ℂ) * (Vᴴ * V) i i else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, signedGramSum]
    have diag (σ : κ → Bool) :
        ((signedColumns V σ)ᴴ * signedColumns V σ) i i = (Vᴴ * V) i i := by
      cases hi : σ i <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, signedColumns, hi]
    simp_rw [diag]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [ite_eq_right h, signedGramSum]
    have flip (σ : κ → Bool) :
        ((signedColumns V (flipInputSign i σ))ᴴ * signedColumns V (flipInputSign i σ)) i j =
          -((signedColumns V σ)ᴴ * signedColumns V σ) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro a _
      cases hi : σ i <;> cases hj : σ j <;>
        simp [Matrix.conjTranspose_apply, signedColumns, flipInputSign, Ne.symm h, hi, hj]
    have cancel := Equiv.sum_comp (flipInputSign i)
      (fun σ => ((signedColumns V σ)ᴴ * signedColumns V σ) i j)
    simp only [flip, Finset.sum_neg_distrib] at cancel
    exact neg_eq_self.mp cancel

end Q484.Spectral
