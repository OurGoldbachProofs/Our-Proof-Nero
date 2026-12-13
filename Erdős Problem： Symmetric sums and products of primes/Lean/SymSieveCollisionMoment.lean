import SymSieveCollisionDef
open Finset Filter
namespace SymPrime.Sieve
noncomputable section

theorem multiple_count (a b q : ℕ) (hq : 0 < q) :
    (((Ico a b).filter fun d => q ∣ d).card : ℝ) ≤ ((b-a : ℕ) : ℝ) / q + 1 := by
  have bound : ((Ico a b).filter fun d => q ∣ d).card ≤ (b-a) / q + 1 := by
    rw [← card_range ((b-a) / q + 1)]
    apply card_le_card_of_injOn (fun d => (d-a) / q)
    · intro d hd
      obtain ⟨hd,h⟩ := mem_filter.mp hd
      obtain ⟨ha,hb⟩ := mem_Ico.mp hd
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · intro i hi j hj e
      obtain ⟨hi,di⟩ := mem_filter.mp hi
      obtain ⟨hj,dj⟩ := mem_filter.mp hj
      have ha := (mem_Ico.mp hi).1
      have hb := (mem_Ico.mp hj).1
      dsimp at e
      have hi' := Nat.mod_add_div (i-a) q
      have hj' := Nat.mod_add_div (j-a) q
      have mi := Nat.mod_lt (i-a) hq
      have mj := Nat.mod_lt (j-a) hq
      rw [e] at hi'
      rcases lt_trichotomy i j with lt | eq | gt
      · have h : q ≤ j-i := Nat.le_of_dvd (by omega) (Nat.dvd_sub dj di)
        omega
      · exact eq
      · have h : q ≤ i-j := Nat.le_of_dvd (by omega) (Nat.dvd_sub di dj)
        omega
  have bound' : (((Ico a b).filter fun d => q ∣ d).card : ℝ) ≤ (((b-a)/q : ℕ) : ℝ) + 1 := by
    exact_mod_cast bound
  apply bound'.trans
  gcongr
  apply (le_div_iff₀ (by positivity : (0:ℝ) < q)).mpr
  exact_mod_cast Nat.div_mul_le_self (b-a) q

def weight (C : ℝ) (p : ℕ) : ℝ := C * (1 / (p : ℝ) ^ (3/2 : ℝ))

theorem moment_bound (C : ℝ) (hC : 0 ≤ C) (s : Finset ℕ) :
    ∑ t ∈ s.powerset, ∏ p ∈ t, weight C p ≤ Real.exp (∑' p : ℕ, weight C p) := by
  have pos : ∀ p, 0 ≤ weight C p := fun p => by unfold weight; positivity
  have summ : Summable (weight C) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left C
  rw [← prod_one_add]
  refine le_trans ?_ (Real.exp_le_exp.mpr (summ.sum_le_tsum s (fun p _ => pos p)))
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun p _ => by linarith [pos p])
  exact fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _

theorem split_weight (C : ℝ) (t : Finset ℕ) (ht : ∀ p ∈ t, 0 < p) :
    ∏ p ∈ t, C / (p : ℝ) = Real.sqrt ((∏ p ∈ t, p : ℕ) : ℝ) * ∏ p ∈ t, weight C p := by
  rw [Nat.cast_prod, Real.sqrt_prod t (fun _ _ => by positivity), ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (0:ℝ) < p := by exact_mod_cast ht p hp
  unfold weight
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,Real.rpow_add h,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.mpr h
  field_simp

end
end SymPrime.Sieve
