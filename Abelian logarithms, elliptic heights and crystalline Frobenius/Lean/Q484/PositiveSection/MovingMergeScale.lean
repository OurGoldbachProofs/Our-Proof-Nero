import Mathlib

namespace Q484.PositiveSection

theorem movingMergeScale (S K : ℝ) (X : ℕ) (M Hcorr B₀ H₀ logDen normE : ℝ)
    (hs : 1 ≤ S) (hk : 16 ≤ K) (hx : (X:ℝ) ≤ Real.exp (S*K))
    (hm : 0 ≤ M) (hmu : M ≤ Real.exp (S*K^6)) (hc : Hcorr ≤ Real.exp (S*K))
    (hb : B₀ ≤ Real.exp (S*K)) (hh : H₀ ≤ S*K) (hd : logDen ≤ S*K^5)
    (he : normE ≤ S*K) :
    let B₁ := (X:ℝ) * M * Hcorr
    max 1 (max B₀ B₁) ≤ Real.exp (S*K^8) ∧
      H₀ + (logDen + normE + Real.log (max 1 B₁)) ≤ S*K^10 := by
  intro B₁
  have hs0 : 0 ≤ S := by linarith
  have hk1 : 1 ≤ K := by linarith
  have hk0 : 0 ≤ K := by linarith
  have hp (a b : ℕ) (h : a ≤ b) : S*K^a ≤ S*K^b :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 h) hs0
  have hg (a : ℕ) : 16 * (S*K^a) ≤ S*K^(a+1) := by
    rw [pow_succ, ← mul_assoc S (K^a) K, mul_comm (16 : ℝ)]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have h1 : S*K ≤ S*K^6 := by simpa using hp 1 6 (by decide)
  have h8 : S*K + S*K^6 + S*K ≤ S*K^8 := by
    have h67 : 16 * (S*K^6) ≤ S*K^7 := hg 6
    linarith only [h1, h67, hp 7 8 (by decide), show 0 ≤ S*K^6 by positivity]
  have hB : B₁ ≤ Real.exp (S*K^8) := by
    calc
      B₁ ≤ Real.exp (S*K) * Real.exp (S*K^6) * Real.exp (S*K) :=
        (mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg X) hm)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul hx hmu hm (Real.exp_pos _).le)
            (Real.exp_pos _).le)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr h8
  have ho : 1 ≤ Real.exp (S*K^8) := Real.one_le_exp (by positivity)
  refine ⟨max_le ho (max_le (hb.trans (Real.exp_le_exp.mpr
    (h1.trans (hp 6 8 (by decide))))) hB), ?_⟩
  have hl : Real.log (max 1 B₁) ≤ S*K^8 := by
    rw [← Real.log_exp (S*K^8)]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le ho hB)
  have h89 : 16 * (S*K^8) ≤ S*K^9 := hg 8
  linarith only [hh, hd, he, hl, h1, hp 5 8 (by decide), hp 6 8 (by decide), h89, hp 9 10 (by decide),
    show 0 ≤ S*K^8 by positivity]

end Q484.PositiveSection
