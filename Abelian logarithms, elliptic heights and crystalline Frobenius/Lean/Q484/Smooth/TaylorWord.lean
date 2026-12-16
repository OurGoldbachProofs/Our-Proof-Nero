import Q484.Smooth.JetAppend

namespace Q484.Smooth

open scoped Kronecker

variable {R Y α : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    [Fintype α] {d : ℕ}

theorem taylorWord (J : ℕ) (M : α → Matrix Y Y ℂ) (w : α → R → List (Fin d))
    (n : ℕ) :
    (∑ a, M a ⊗ₖ tensorJetWord ℂ J (w a)) ^ n =
      ∑ u : Fin n → α, (List.ofFn (fun j => M (u j))).prod ⊗ₖ
        tensorJetWord ℂ J (fun r => (List.ofFn (fun j => w (u j) r)).flatten) := by
  induction n with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    simp only [List.ofFn_zero, List.prod_nil, List.flatten_nil, tensorJetWord_nil]
    ext ⟨a,b⟩ ⟨c,e⟩ : 1
    by_cases ha : a = c <;> by_cases hb : b = e <;>
      simp [Matrix.kronecker_apply, Matrix.one_apply, ha, hb]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
    rw [pow_succ', ih, Finset.sum_mul, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Matrix.mul_kronecker_mul]
    simp [e, Fin.consEquiv, List.ofFn_succ, tensorJetWord_append]

end Q484.Smooth
