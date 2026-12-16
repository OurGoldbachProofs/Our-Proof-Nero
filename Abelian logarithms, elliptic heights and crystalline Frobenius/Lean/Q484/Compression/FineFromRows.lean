import Q484.Compression.Tile

namespace Q484.Compression

private theorem fine_from_rows_aux (n : ℕ) {A f d Q : ℕ} {R : ℝ}
    (ha : 2 ≤ A) (hf : f ≤ A) (hs : 16 * (A : ℝ)^(n+1) ≤ R)
    (hr : R^8 ≤ (tileRows d Q : ℝ)) :
    Q*f*2*A^(n*2) < d := by
  have hu : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have hp : 0 < (A : ℝ) := zero_lt_one.trans_le hu
  have hR : 1 ≤ R := (one_le_mul_of_one_le_of_one_le
    (show (1 : ℝ) ≤ 16 by norm_num) (one_le_pow₀ hu)).trans hs
  have hh : f*2*A^(n*2) < tileRows d Q := by
    have h₁ : ((f : ℝ)*2*(A : ℝ)^(n*2)) < (tileRows d Q : ℝ) := by
      calc
        _ ≤ (A : ℝ)*2*(A : ℝ)^(n*2) := by gcongr
        _ = 2 * (A : ℝ)^(n*2+1) := by rw [pow_succ (A : ℝ) (n*2)]; ring
        _ ≤ 2 * (A : ℝ)^((n+1)*2) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) (by norm_num)
        _ < 16^2 * (A : ℝ)^((n+1)*2) := by gcongr; norm_num
        _ = (16 * (A : ℝ)^(n+1))^2 := by rw [mul_pow, ← pow_mul]
        _ ≤ R^2 := by gcongr
        _ ≤ R^8 := pow_le_pow_right₀ hR (by decide)
        _ ≤ _ := hr
    exact_mod_cast h₁
  convert tileRows_minimal d Q _ hh using 1
  ac_rfl

theorem fine_from_rows {A f d Q : ℕ} {R : ℝ}
    (ha : 2 ≤ A) (hf : f ≤ A) (hs : 16 * (A : ℝ)^501 ≤ R)
    (hr : R^8 ≤ (tileRows d Q : ℝ)) :
    Q*f*2*A^1000 < d :=
  fine_from_rows_aux 500 ha hf hs hr

end Q484.Compression

