import Mathlib

namespace Q484.Spectral
open scoped Matrix
noncomputable section

variable {α ι : Type*} {d : α → Type*} [Fintype α]

/-- Each letter on each leg receives its own sign, shared across words. -/
def legSign (σ : ∀ i, d i → Bool) (x : ∀ i, d i) : ℂ :=
  ∏ i, if σ i (x i) then (-1 : ℂ) else 1

def legSignedColumns (V : Matrix ι (∀ i, d i) ℂ) (σ : ∀ i, d i → Bool) :
    Matrix ι (∀ i, d i) ℂ :=
  Matrix.of fun a x => legSign σ x * V a x

private theorem legSign_unit (σ : ∀ i, d i → Bool) (x : ∀ i, d i) :
    star (legSign σ x) * legSign σ x = 1 := by
  unfold legSign
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases h : σ i (x i) <;> simp [h]

variable [DecidableEq α] [∀ i, DecidableEq (d i)]

private def flipLeg (x : ∀ i, d i) (i : α) : Equiv.Perm (∀ k, d k → Bool) where
  toFun σ k a := if k = i ∧ a = x k then !(σ k a) else σ k a
  invFun σ k a := if k = i ∧ a = x k then !(σ k a) else σ k a
  left_inv σ := by funext k a; by_cases h : k = i ∧ a = x k <;> simp [h]
  right_inv σ := by funext k a; by_cases h : k = i ∧ a = x k <;> simp [h]

private theorem legSign_flip (σ : ∀ i, d i → Bool) (x : ∀ i, d i) (i : α) :
    legSign (flipLeg x i σ) x = -legSign σ x := by
  unfold legSign
  have rest :
      (∏ k ∈ Finset.univ.erase i, if flipLeg x i σ k (x k) then (-1 : ℂ) else 1) =
      ∏ k ∈ Finset.univ.erase i, if σ k (x k) then (-1 : ℂ) else 1 := by
    refine Finset.prod_congr rfl ?_
    intro k hk
    simp [flipLeg, (Finset.mem_erase.mp hk).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), rest,
    ← Finset.mul_prod_erase Finset.univ (fun k => if σ k (x k) then (-1 : ℂ) else 1)
      (Finset.mem_univ i)]
  cases h : σ i (x i) <;> simp [flipLeg, h]

private theorem legSign_keep (σ : ∀ i, d i → Bool) (x y : ∀ i, d i) (i : α)
    (h : x i ≠ y i) : legSign (flipLeg x i σ) y = legSign σ y := by
  unfold legSign
  refine Finset.prod_congr rfl ?_
  intro k _
  by_cases hk : k = i
  · subst k
    simp [flipLeg, Ne.symm h]
  · simp [flipLeg, hk]

variable [∀ i, Fintype (d i)] [Fintype ι]

def legSignedGramSum (V : Matrix ι (∀ i, d i) ℂ) (x y : ∀ i, d i) : ℂ :=
  ∑ σ : ∀ i, d i → Bool, ((legSignedColumns V σ)ᴴ * legSignedColumns V σ) x y

/-- Appendix B, Gram matrix summed over independent signs on each leg. -/
theorem legSignedGramSum_eq (V : Matrix ι (∀ i, d i) ℂ) (x y : ∀ i, d i) :
    legSignedGramSum V x y =
      if x = y then (Fintype.card (∀ i, d i → Bool) : ℂ) * (Vᴴ * V) x x else 0 := by
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, legSignedGramSum]
    have diag (σ : ∀ i, d i → Bool) :
        ((legSignedColumns V σ)ᴴ * legSignedColumns V σ) x x = (Vᴴ * V) x x := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro a _
      simp only [Matrix.conjTranspose_apply, legSignedColumns, Matrix.of_apply, star_mul]
      rw [mul_assoc, ← mul_assoc (star (legSign σ x)), legSign_unit, one_mul]
    simp_rw [diag]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [ite_eq_right h, legSignedGramSum]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have flip (σ : ∀ i, d i → Bool) :
        ((legSignedColumns V (flipLeg x i σ))ᴴ * legSignedColumns V (flipLeg x i σ)) x y =
          -((legSignedColumns V σ)ᴴ * legSignedColumns V σ) x y := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro a _
      simp [Matrix.conjTranspose_apply, legSignedColumns, legSign_flip, legSign_keep σ x y i hi]
    have cancel := Equiv.sum_comp (flipLeg x i)
      (fun σ => ((legSignedColumns V σ)ᴴ * legSignedColumns V σ) x y)
    simp only [flip, Finset.sum_neg_distrib] at cancel
    exact neg_eq_self.mp cancel

end
end Q484.Spectral
