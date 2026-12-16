import Q484.Spectral.NetworkSaving

namespace Q484.Spectral

/-- The right endpoint bears the last transport. The left endpoint
is a local factor and has zero logarithmic cost. -/
def factorExpense (s : ℕ) (cost : ℕ → ℝ) : (Fin s ⊕ Bool) → ℝ
  | .inl i => cost i.rev.val
  | .inr true => cost s
  | .inr false => 0

theorem factorExpense_sum (s : ℕ) (cost : ℕ → ℝ) :
    ∑ i, factorExpense s cost i = ∑ i : Fin (s+1), cost i.val := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_eq_sum_range,
    Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range cost s]
  simp only [factorExpense, add_zero]
  congr 1
  let e : Fin s ≃ Fin s := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact e.sum_comp (fun i => cost i.val)

end Q484.Spectral
