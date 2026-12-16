import Mathlib

namespace Q484.Local
open MvPolynomial
noncomputable section

variable {V W S I F : Type*} [Field F]

/-- Fully expanded parameter monomials in (tay) and (jet), lines 972–998.
The three exponents count the original Taylor factors and the two
parameter slots of the final tangent substitution. A missing slot has
exponent zero. Terms with identical exponents have combined coefficients.
A discarded row has empty support. -/
def truncatedShift (A J : ℕ)
    (terms : W → S → I → I → Finset ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)))
    (coeff : W → S → I → I → ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)) → F)
    (w : W) (u : S) : Matrix I I (MvPolynomial V F) :=
  Matrix.of fun i j =>
    ∑ t ∈ (terms w u i j).filter (fun t =>
      t.1.sum (fun _ n => n) ≤ A ∧
      t.2.1.sum (fun _ n => n) < J ∧ t.2.2.sum (fun _ n => n) < J),
      monomial t.1 (coeff w u i j t) *
        (monomial t.2.1 (1 : F) * monomial t.2.2 (1 : F))

theorem truncatedShift_degree (A J : ℕ)
    (terms : W → S → I → I → Finset ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)))
    (coeff : W → S → I → I → ((V →₀ ℕ) × (V →₀ ℕ) × (V →₀ ℕ)) → F)
    (w : W) (u : S) (i j : I) :
    (truncatedShift A J terms coeff w u i j).totalDegree ≤ A + 2 * (J - 1) := by
  simp only [truncatedShift, Matrix.of_apply]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro t ht
  obtain ⟨ha,hb,hc⟩ := (Finset.mem_filter.mp ht).2
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add ((totalDegree_monomial_le _ _).trans ha)
  rw [two_mul]
  apply (totalDegree_mul _ _).trans
  exact Nat.add_le_add ((totalDegree_monomial_le _ _).trans (Nat.le_sub_one_of_lt hb))
    ((totalDegree_monomial_le _ _).trans (Nat.le_sub_one_of_lt hc))

end
end Q484.Local
