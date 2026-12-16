import Mathlib

/-! Degree of a path expansion of an entry, Q484_Heights_Frobenius.tex,
lines 4782–4786. Repeated parameters may use the same variable. -/
namespace Q484.Readout
open MvPolynomial
noncomputable section

variable {σ L P : Type} [Fintype L] [Fintype P] {t s : ℕ}

private theorem sumDegreeBound {I : Type} (S : Finset I)
    (p : I → MvPolynomial σ ℤ) (n : ℕ) (h : ∀ i, (p i).totalDegree ≤ n) :
    (∑ i ∈ S, p i).totalDegree ≤ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i) ih)

private theorem prodDegreeBound {I : Type} (S : Finset I)
    (p : I → MvPolynomial σ ℤ) (n : ℕ) (h : ∀ i, (p i).totalDegree ≤ n) :
    (∏ i ∈ S, p i).totalDegree ≤ S.card * n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i) ih)

variable (a : L → MvPolynomial σ ℤ)
    (e₁ e₂ : L → Fin t → P → MvPolynomial σ ℤ)
    (b₁ b₂ : L → Fin t → P → Fin s → MvPolynomial σ ℤ)

def networkPolynomial : MvPolynomial σ ℤ :=
  ∑ l, a l * ∏ j, ∑ p, e₁ l j p * e₂ l j p * ∏ i, b₁ l j p i * b₂ l j p i

theorem networkPolynomial_degree
    (ha : ∀ l, (a l).totalDegree ≤ 1)
    (he₁ : ∀ l j p, (e₁ l j p).totalDegree ≤ 1)
    (he₂ : ∀ l j p, (e₂ l j p).totalDegree ≤ 1)
    (hb₁ : ∀ l j p i, (b₁ l j p i).totalDegree ≤ 1)
    (hb₂ : ∀ l j p i, (b₂ l j p i).totalDegree ≤ 1) :
    (networkPolynomial a e₁ e₂ b₁ b₂).totalDegree ≤ 1 + t * (2 + 2 * s) := by
  unfold networkPolynomial
  apply sumDegreeBound
  intro l
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (ha l) ?_)
  rw [show t * (2 + 2 * s) = (Finset.univ : Finset (Fin t)).card * (2 + 2 * s) by simp]
  apply prodDegreeBound
  intro j
  apply sumDegreeBound
  intro p
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (he₁ l j p) (he₂ l j p))) ?_)
  rw [show 2 * s = (Finset.univ : Finset (Fin s)).card * 2 by simp [Nat.mul_comm]]
  apply prodDegreeBound
  intro i
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hb₁ l j p i) (hb₂ l j p i))

end
end Q484.Readout


