import Mathlib

namespace Q484.Local

open Polynomial

variable {K I : Type*} [Field K] [DecidableEq I]

noncomputable def rowBasis (x : I → K) (S : Finset I) (j : I) : K[X] :=
  ∏ k ∈ S.erase j, (X - C (x k)) * C ((x j - x k)⁻¹)

theorem rowBasis_degree (x : I → K) (S : Finset I) (j : I) :
    (rowBasis x S j).natDegree ≤ (S.erase j).card := by
  unfold rowBasis
  generalize S.erase j = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    refine natDegree_mul_le.trans ?_
    have h : ((X - C (x k)) * C ((x j - x k)⁻¹)).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    exact (Nat.add_le_add h ih).trans (by omega)

theorem rowBasis_eval (x : I → K) (hx : Function.Injective x)
    (S : Finset I) (i : I) (hi : i ∈ S) (j : I) :
    (rowBasis x S j).eval (x i) = if i = j then 1 else 0 := by
  unfold rowBasis
  rw [Polynomial.eval_prod]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro k hk
    have h : x i - x k ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hk).1.symm)
    simp [h]
  · rw [ite_eq_right e]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e, hi⟩) (by simp)

def rowVandermonde (x : I → K) (c : ℕ) : Matrix I (Fin c) K :=
  Matrix.of fun i h => x i ^ h.val

noncomputable def rowLagrange (x : I → K) (S : Finset I) (c : ℕ) :
    Matrix (Fin c) I K :=
  Matrix.of fun h j => if j ∈ S then (rowBasis x S j).coeff h.val else 0

/-- The interpolation premise of commonCorrection_exceptional, with a fixed
column budget c even when fewer than c rows are exceptional. -/
theorem rowLagrange_identity (x : I → K) (hx : Function.Injective x)
    (S : Finset I) (c : ℕ) (hc : S.card ≤ c)
    (i : I) (hi : i ∈ S) (j : I) :
    (rowVandermonde x c * rowLagrange x S c) i j = (1 : Matrix I I K) i j := by
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j ∈ S
  · have hd : (rowBasis x S j).natDegree < c :=
      (rowBasis_degree x S j).trans_lt ((Finset.card_erase_lt_of_mem hj).trans_le hc)
    simp only [rowVandermonde, rowLagrange, Matrix.of_apply, ite_eq_left hj]
    rw [← rowBasis_eval x hx S i hi j]
    change (∑ h : Fin c, (fun n : ℕ => x i ^ n * (rowBasis x S j).coeff n) h.val) = _
    refine (Fin.sum_univ_eq_sum_range
      (fun n : ℕ => x i ^ n * (rowBasis x S j).coeff n) c).trans ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    symm
    simp only [mul_comm (x i ^ _)]
    apply Finset.sum_subset
    · intro n hn
      apply Finset.mem_range.mpr
      by_contra! h
      exact (Polynomial.mem_support_iff.mp hn)
        (Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_le h))
    · intro n _ hn
      have hz : (rowBasis x S j).coeff n = 0 := by simpa using hn
      simp [hz]
  · have h : i ≠ j := fun e => hj (e ▸ hi)
    simp [rowLagrange, hj, h]

end Q484.Local
