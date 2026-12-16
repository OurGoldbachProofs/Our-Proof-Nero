import Mathlib

open Filter

namespace Q473Plus.Volume

theorem boundary_polynomial_expansion {r : ℕ} (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ r) (x : ℝ) :
    p.eval x = p.coeff r * x ^ r +
      ∑ j : Fin r, p.coeff (r - (j.val + 1)) * x ^ (r - (j.val + 1)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
    add_comm, ← Finset.sum_range_reflect (fun j => p.coeff j * x ^ j) r,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [show r - 1 - j.val = r - (j.val + 1) by omega]

/-- At fixed level one may choose different Hilbert polynomials and
different thresholds for the various short rays. The coefficient in
degree r works also for an empty marked locus. -/
theorem simultaneous_hilbert_formula {ι : Type*} [Fintype ι] {r : ℕ}
    (h : ℕ → ι → ℝ) (m : ℕ → ℕ) (a : ι → ℝ)
    (poly : ∀ v, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧ p.coeff r = a v ∧
      ∀ᶠ k in atTop, h k v = p.eval (m k : ℝ)) :
    ∃ coeff : ι → Fin r → ℝ, ∀ᶠ k in atTop, ∀ v,
      h k v = a v * (m k : ℝ) ^ r +
        ∑ j : Fin r, coeff v j * (m k : ℝ) ^ (r - (j.val + 1)) := by
  choose p hp using poly
  refine ⟨fun v j => (p v).coeff (r - (j.val + 1)), ?_⟩
  apply Filter.eventually_all.mpr
  intro v
  filter_upwards [(hp v).2.2] with k hk
  rw [hk, boundary_polynomial_expansion (p v) (hp v).1, (hp v).2.1]

end Q473Plus.Volume
