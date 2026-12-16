import Mathlib

namespace Q484.Smooth

variable {α R Y : Type*} {d : ℕ}

theorem jetSymbol_length (w : α → R → List (Fin d))
    (hw : ∀ a r, (w a r).length ≤ 1) {n : ℕ} (u : Fin n → α) (r : R) :
    (List.ofFn (fun j => w (u j) r)).flatten.length ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append]
    have := ih (fun j => u j.succ)
    have := hw (u 0) r
    omega

variable [Fintype α] [Fintype R] [Fintype Y] [DecidableEq Y]

private theorem symbolSum {n : ℕ} (f : (Fin (n + 1) → α) → Matrix Y Y ℂ) :
    ∑ u, f u = ∑ a : α, ∑ v : Fin n → α, f (Fin.cons a v) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem jetSymbol_pow (M : α → Matrix Y Y ℂ) (w : α → R → List (Fin d))
    (z : R → Fin d → ℂ) (n : ℕ) :
    (∑ a, (∏ r, ((w a r).map (z r)).prod) • M a) ^ n =
      ∑ u : Fin n → α,
        (∏ r, (((List.ofFn (fun j => w (u j) r)).flatten).map (z r)).prod) •
          (List.ofFn (fun j => M (u j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul, symbolSum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
      List.map_append, List.prod_append, List.prod_cons, Finset.prod_mul_distrib,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    exact congrArg (fun c : ℂ => c • (M a * (List.ofFn (fun j => M (v j))).prod))
      (mul_comm _ _)

end Q484.Smooth
