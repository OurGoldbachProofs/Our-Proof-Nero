import Q484.Spectral.LegSign

namespace Q484.Spectral
open scoped Matrix
variable {α ι : Type*} {d : α → Type*} [Fintype α] [DecidableEq α]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

def legPerm (π : ∀ i, Equiv.Perm (d i)) : Equiv.Perm (∀ i, d i) where
  toFun x i := π i (x i)
  invFun x i := (π i).symm (x i)
  left_inv x := by funext i; exact (π i).symm_apply_apply (x i)
  right_inv x := by funext i; exact (π i).apply_symm_apply (x i)

/-- Independent permutations are transitive on the dependent product. -/
theorem legPermEvalSum (f : (∀ i, d i) → ℂ) (x : ∀ i, d i) :
    (∑ π : ∀ i, Equiv.Perm (d i), f (legPerm π x)) * (Fintype.card (∀ i, d i) : ℂ) =
      (Fintype.card (∀ i, Equiv.Perm (d i)) : ℂ) * ∑ y, f y := by
  have heq (y : ∀ i, d i) : (∑ π : ∀ i, Equiv.Perm (d i), f (legPerm π x)) =
      ∑ π : ∀ i, Equiv.Perm (d i), f (legPerm π y) := by
    let τ : ∀ i, Equiv.Perm (d i) := fun i => Equiv.swap (x i) (y i)
    have act (π : ∀ i, Equiv.Perm (d i)) : legPerm (π * τ) y = legPerm π x := by
      funext i
      change π i (Equiv.swap (x i) (y i) (y i)) = π i (x i)
      rw [Equiv.swap_apply_right]
    have e := Equiv.sum_comp (Equiv.mulRight τ)
      (fun π : ∀ i, Equiv.Perm (d i) => f (legPerm π y))
    change (∑ π : ∀ i, Equiv.Perm (d i), f (legPerm (π * τ) y)) = _ at e
    simp only [act] at e
    exact e
  calc
    _ = ∑ _y : ∀ i, d i, ∑ π : ∀ i, Equiv.Perm (d i), f (legPerm π x) := by simp [mul_comm]
    _ = ∑ y : ∀ i, d i, ∑ π : ∀ i, Equiv.Perm (d i), f (legPerm π y) :=
      Finset.sum_congr rfl fun y _ => heq y
    _ = ∑ _π : ∀ i, Equiv.Perm (d i), ∑ y, f y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun π _ => Equiv.sum_comp (legPerm π) f
    _ = _ := by simp

/-- Appendix B. Independent permutations and signs on each input leg. -/
theorem legRandomizedGramSum [Fintype ι] (V : Matrix ι (∀ i, d i) ℂ) (x y : ∀ i, d i) :
    (∑ π : ∀ i, Equiv.Perm (d i), legSignedGramSum (V.submatrix id (legPerm π)) x y) *
      (Fintype.card (∀ i, d i) : ℂ) =
    if x = y then (Fintype.card (∀ i, d i → Bool) : ℂ) *
      (Fintype.card (∀ i, Equiv.Perm (d i)) : ℂ) * (Vᴴ * V).trace else 0 := by
  by_cases h : x = y
  · subst y
    have diag (π : ∀ i, Equiv.Perm (d i)) :
        ((V.submatrix id (legPerm π))ᴴ * V.submatrix id (legPerm π)) x x =
          (Vᴴ * V) (legPerm π x) (legPerm π x) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [legSignedGramSum_eq, ite_true, diag, ← Finset.mul_sum, mul_assoc]
    exact congrArg (fun z : ℂ => (Fintype.card (∀ i, d i → Bool) : ℂ) * z)
      (legPermEvalSum (fun k => (Vᴴ * V) k k) x)
  · simp [legSignedGramSum_eq, h]

end Q484.Spectral
