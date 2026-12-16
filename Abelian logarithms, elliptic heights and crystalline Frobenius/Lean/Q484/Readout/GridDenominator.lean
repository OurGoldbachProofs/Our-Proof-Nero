import Q484.Criterion.JetCoefficients
import Q484.Stopping.Lagrange

namespace Q484.Readout
open Q484.Criterion Q484.Stopping Polynomial Finset

private theorem grid_diff_prod (j m : ℕ) :
    (∏ i ∈ range (j+m+1), if i = j then (1 : ℂ) else (j : ℂ) - i) =
      (j.factorial : ℂ) * (-1)^m * m.factorial := by
  induction m with
  | zero =>
    rw [Nat.add_zero, prod_range_succ, ite_eq_left rfl, mul_one, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [← prod_range_reflect]
    have fact : (∏ i ∈ range j, ((i : ℂ)+1)) = (j.factorial : ℂ) := by
      induction j with
      | zero => simp
      | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ, mul_comm]
    rw [← fact]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [ite_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  | succ m ih =>
    rw [show j + m.succ = j + m + 1 by omega, prod_range_succ, ih,
      ite_eq_right (by omega), pow_succ, Nat.factorial_succ]
    push_cast
    ring

theorem gridDenominator {D : ℕ} (j : Fin (D+1)) :
    (∏ i ∈ univ.erase j, (gridNode ℂ j - gridNode ℂ i)) =
      (j.val.factorial : ℂ) * (-1)^(D-j.val) * (D-j.val).factorial := by
  have h := grid_diff_prod j.val (D-j.val)
  rw [Nat.add_sub_of_le (by omega : j.val ≤ D), ← Fin.prod_univ_eq_prod_range] at h
  rw [← h, ← mul_prod_erase _ _ (mem_univ j), ite_eq_left rfl, one_mul]
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (fun e => (mem_erase.mp hi).1 (Fin.ext e))]
  rfl

private theorem gridNumerator {D : ℕ} (s : Finset (Fin (D+1))) (n : ℕ) :
    ∃ a : ℤ, (∏ i ∈ s, (X - C (gridNode ℂ i))).coeff n = (a : ℂ) := by
  let P : ℤ[X] := ∏ i ∈ s, (X - C (i.val : ℤ))
  refine ⟨P.coeff n, ?_⟩
  have h := Polynomial.coeff_map (Int.castRingHom ℂ) n (p := P)
  simpa [P, Polynomial.map_prod, gridNode] using h

theorem gridLagrange_bound {D : ℕ} (j : Fin (D+1)) (n : ℕ) :
    ‖(lagrangeRow (univ.erase j) (gridNode ℂ) (gridNode ℂ j)).coeff n‖ ≤
      (1 + (D : ℝ))^D := by
  have hd : (∏ i ∈ univ.erase j, ‖gridNode ℂ j - gridNode ℂ i‖⁻¹) ≤ 1 := by
    rw [prod_inv_distrib, ← norm_prod, gridDenominator]
    apply inv_le_one_of_one_le₀
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hn : ∀ i ∈ univ.erase j, ‖gridNode ℂ i‖ ≤ (D : ℝ) := by
    intro i _
    rw [gridNode, Complex.norm_natCast]
    exact_mod_cast (show i.val ≤ D by omega)
  simpa [card_erase_of_mem] using
    lagrangeCoeffBound _ _ _ _ _ (Nat.cast_nonneg D) hn hd n

theorem gridLagrange_integer {D : ℕ} (j : Fin (D+1)) (n : ℕ) :
    ∃ a : ℤ, (D.factorial : ℂ) *
        (lagrangeRow (univ.erase j) (gridNode ℂ) (gridNode ℂ j)).coeff n = (a : ℂ) ∧
      ‖(a : ℂ)‖ ≤ (D.factorial : ℝ) * (1 + (D : ℝ))^D := by
  obtain ⟨a, ha⟩ := gridNumerator (univ.erase j) n
  refine ⟨(D.choose j.val : ℤ) * (-1)^(D-j.val) * a, ?_⟩
  suffices h : (D.factorial : ℂ) *
      (lagrangeRow (univ.erase j) (gridNode ℂ) (gridNode ℂ j)).coeff n =
      (((D.choose j.val : ℤ) * (-1)^(D-j.val) * a : ℤ) : ℂ) by
    refine ⟨h, ?_⟩
    rw [← h, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (gridLagrange_bound j n) (by positivity)
  rw [lagrangeRow, coeff_C_mul, ha, prod_inv_distrib, gridDenominator]
  push_cast
  rw [← mul_assoc]
  congr 1
  rw [← div_eq_mul_inv, div_eq_iff (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by norm_num))) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
  have hf := Nat.choose_mul_factorial_mul_factorial (show j.val ≤ D by omega)
  have hc : (D.choose j.val : ℂ) * j.val.factorial * (D-j.val).factorial =
      D.factorial := by exact_mod_cast hf
  have hs : ((-1 : ℂ)^(D-j.val))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [← hc]
  linear_combination -((D.choose j.val : ℂ) * j.val.factorial * (D-j.val).factorial) * hs

end Q484.Readout

