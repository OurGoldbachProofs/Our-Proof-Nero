import Mathlib

namespace Q484.Readout
open Polynomial

variable {σ : Type*} (P : MvPolynomial σ ℤ) (d r : ℕ) (digit : σ → ℂ[X])

/-- The Laurent substitution of lines 4792–4808 after shifting by r*d. -/
noncomputable def shiftedNetwork : ℂ[X] :=
  ∑ e ∈ P.support, C (P.coeff e : ℂ) * X ^ (r * (d - e.sum (fun _ m => m))) *
    e.prod (fun i m => digit i ^ m)

private theorem sum_degree_bound {α : Type*} (s : Finset α) (f : α → ℂ[X]) (b : ℕ)
    (h : ∀ a ∈ s, (f a).natDegree ≤ b) : (∑ a ∈ s, f a).natDegree ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact natDegree_add_le _ _ |>.trans (max_le (h a (by simp))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem shiftedNetwork_degree (hP : P.totalDegree ≤ d)
    (hdigit : ∀ i, (digit i).natDegree ≤ 2*r) :
    (shiftedNetwork P d r digit).natDegree ≤ 2*r*d := by
  unfold shiftedNetwork
  apply sum_degree_bound
  intro e he
  have h : e.sum (fun _ m => m) ≤ d :=
    le_trans (Finset.le_sup (f := fun a : σ →₀ ℕ => a.sum (fun _ m => m)) he) hP
  have hp : (e.prod (fun i m => digit i ^ m)).natDegree ≤ 2*r*e.sum (fun _ m => m) := by
    simp only [Finsupp.prod, Finsupp.sum, Finset.mul_sum]
    apply (natDegree_prod_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [natDegree_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (hdigit i)
  apply (natDegree_mul_le).trans
  refine (Nat.add_le_add natDegree_mul_le hp).trans ?_
  rw [natDegree_C, zero_add, natDegree_X_pow]
  calc
    _ ≤ 2*r*(d - e.sum (fun _ m => m)) + 2*r*e.sum (fun _ m => m) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel h]

theorem shiftedNetwork_eval (hP : P.totalDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (shiftedNetwork P d r digit).eval z = z^(r*d) *
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (digit i).eval z / z^r) P := by
  rw [shiftedNetwork, eval_finsetSum, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h : e.sum (fun _ m => m) ≤ d :=
    le_trans (Finset.le_sup (f := fun a : σ →₀ ℕ => a.sum (fun _ m => m)) he) hP
  have hh : z^(r*d) = z^(r*(d - e.sum (fun _ m => m))) * (z^r)^e.sum (fun _ m => m) := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h]
  rw [hh]
  simp only [Finsupp.prod, Finsupp.sum, eval_mul, eval_C, eval_pow, eval_X,
    eval_prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    Int.coe_castRingHom]
  field_simp

end Q484.Readout
