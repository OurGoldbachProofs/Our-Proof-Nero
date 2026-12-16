import Q484.Stopping.Lagrange

namespace Q484.Stopping
open Polynomial

variable {m : ℕ}

/- Lines 277–282 and 1236. One frequency block after Fourier inversion. -/
noncomputable def jetBlock (x : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => x j ^ i.val / (i.val.factorial : ℂ)

noncomputable def jetBlockInverse (x : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (j.val.factorial : ℂ) *
    (lagrangeRow (Finset.univ.erase i) x (x i)).coeff j.val

theorem lagrangeRow_natDegree_le {ι : Type*} (s : Finset ι) (x : ι → ℂ) (z : ℂ) :
    (lagrangeRow s x z).natDegree ≤ s.card := by
  classical
  unfold lagrangeRow
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C, add_comm]
    exact Nat.add_le_add_right ih 1

theorem jetBlock_eval (p : ℂ[X]) (hp : p.natDegree < m) (z : ℂ) :
    (∑ k : Fin m, p.coeff k.val * z ^ k.val) = p.eval z := by
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * z ^ k), eval_eq_sum_range]
  symm
  refine Finset.sum_subset (Finset.range_mono hp) ?_
  intro k _ hk
  have h : p.natDegree < k := by
    simp only [Finset.mem_range] at hk
    omega
  rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]

theorem jetBlock_left_inverse (x : Fin m → ℂ) (hx : Function.Injective x) :
    jetBlockInverse x * jetBlock x = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let p := lagrangeRow (Finset.univ.erase i) x (x i)
  have hp : p.natDegree < m := by
    refine lt_of_le_of_lt (lagrangeRow_natDegree_le _ _ _) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have := i.isLt
    omega
  trans p.eval (x j)
  · rw [← jetBlock_eval p hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (k.val.factorial : ℂ) * p.coeff k.val *
      (x j ^ k.val / (k.val.factorial : ℂ)) = _
    have hn : (k.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k.val
    rw [← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ hn]
  · by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      exact lagrangeRow_self _ _ _ fun k hk he =>
        (Finset.mem_erase.mp hk).1 (hx he.symm)
    · rw [if_neg h]
      exact lagrangeRow_other _ _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)

end Q484.Stopping
