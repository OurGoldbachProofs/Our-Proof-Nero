import Q484.Signed.CMMarkMixed

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F]

noncomputable def bSeries (b : ℕ → F) (i : ℕ) : PowerSeries F :=
  PowerSeries.mk fun j => b (i+j) / (j.factorial : F)

theorem cm_mark_mixed_coeff (b : ℕ → F) (r : ℕ → PowerSeries F) (hr0 : r 0 = 1)
    (hr : ∀ n, r (n+1) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : PowerSeries F) * (-bSeries b i * r (n-i))) (k n : ℕ) :
    (k.factorial : F) * coeff k (r n) = cmMarkMixed b k n := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      by_cases hk : k = 0
      · subst k
        simp [hr0]
      · simp [hr0, coeff_one, hk]
    | succ n =>
      rw [hr, cmMarkMixed_succ, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hc : (n.choose i : PowerSeries F) = PowerSeries.C (n.choose i : F) :=
        (map_natCast PowerSeries.C _).symm
      rw [hc, coeff_C_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l =>
          coeff j (-bSeries b i) * coeff l (r (n-i))), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have he : (k.choose j : F) * j.factorial * (k-j).factorial = k.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      have hb : (j.factorial : F) * coeff j (-bSeries b i) = -b (i+j) := by
        rw [map_neg, bSeries, coeff_mk, mul_neg, mul_comm,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      rw [← ih (n-i) (by omega) (k-j), ← he, ← hb]
      ring

end Q484.Signed
