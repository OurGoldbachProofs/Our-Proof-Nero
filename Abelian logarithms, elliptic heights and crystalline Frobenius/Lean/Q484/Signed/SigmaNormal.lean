import Q484.Signed.SigmaEven

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [Field K]

theorem sigmaEven.mul {f g : PowerSeries K} (hf : sigmaEven f) (hg : sigmaEven g) :
    sigmaEven (f * g) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i + j = n := by simpa using hij
  by_cases hi : Odd i
  · simp [hf i hi]
  have hj : Odd j := by
    rw [Nat.odd_iff] at hn hi ⊢
    omega
  simp [hg j hj]

theorem sigmaEven.pow {f : PowerSeries K} (hf : sigmaEven f) (n : ℕ) :
    sigmaEven (f ^ n) := by
  induction n with
  | zero =>
    intro i hi
    have h : i ≠ 0 := by rw [Nat.odd_iff] at hi; omega
    simp [coeff_one, h, Ne.symm h]
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem sigma_normal {F G f g N D B : PowerSeries K} {l : K} {n : ℕ}
    (hF : F = X * f) (hG : G = X * g)
    (hf : sigmaEven f) (hg : sigmaEven g)
    (hcf : constantCoeff f = l) (hcg : constantCoeff g = 1)
    (hN : sigmaEven N) (hcN : constantCoeff N = l ^ 2)
    (hD : D = X ^ (2 * n - 2)) (hn : 0 < n)
    (he : B * D = N * G ^ (2 * n)) (hl : l ≠ 0) :
    ∃ a b : PowerSeries K, F ^ 2 = X ^ 2 * a ∧ B = X ^ 2 * b ∧
      constantCoeff a = constantCoeff b ∧ constantCoeff b ≠ 0 ∧
      sigmaEven (F ^ 2) ∧ sigmaEven B := by
  have hx : sigmaEven ((X : PowerSeries K) ^ 2) := by
    intro i hi
    have h : i ≠ 2 := by rw [Nat.odd_iff] at hi; omega
    simp [coeff_X_pow, h, Ne.symm h]
  have hA : F ^ 2 = X ^ 2 * f ^ 2 := by rw [hF, mul_pow]
  have hB : B = X ^ 2 * (N * g ^ (2 * n)) := by
    apply mul_right_cancel₀ (show D ≠ 0 by rw [hD]; exact pow_ne_zero _ PowerSeries.X_ne_zero)
    have hp : (X : PowerSeries K) ^ (2 * n) = X ^ 2 * D := by
      rw [hD, ← pow_add, show 2 + (2 * n - 2) = 2 * n by omega]
    rw [he, hG, mul_pow, hp]
    ring
  refine ⟨_, _, hA, hB, ?_, ?_, ?_, ?_⟩
  · simp [hcf, hcg, hcN]
  · simp [hcN, hcg, hl]
  · rw [hA]
    exact hx.mul (hf.pow 2)
  · rw [hB]
    exact hx.mul (hN.mul (hg.pow _))

end Q484.Signed
