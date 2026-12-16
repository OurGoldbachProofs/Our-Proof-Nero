import Mathlib

namespace Q484.ExtensionsFull

set_option maxHeartbeats 1200000

/-- Uniform bounds on the error and the size of one physical operator. -/
theorem point_mass (X : ℝ) (U k bits U₀ M T waves dim r : ℕ)
    (opBound B scaleBound α : ℝ) (hX : 4 ≤ X) (hU : 1 ≤ U)
    (hw : (waves : ℝ) ≤ X) (hd : (dim : ℝ) ≤ X) (hr : (r : ℝ) ≤ X)
    (hop₀ : 0 ≤ opBound) (hop : opBound ≤ X) (hB₀ : 0 ≤ B) (hB : B ≤ X)
    (hs₀ : 0 ≤ scaleBound) (hs : scaleBound ≤ X)
    (hc : (2 : ℝ)^(2*U₀+2*M+T+1) ≤ X) (hm : (2 : ℝ)^M ≤ X)
    (hk : k*(3*2^k) ≤ U) (hkX : ((k*(3*2^k) : ℕ) : ℝ) ≤ X)
    (ha : 0 ≤ α) :
    let δ := (waves : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * B)^(k * (3 * 2^k)) * α))
    let R := ((waves : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * opBound) +
      (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits) + δ) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits) + (2^M + 2 / (2 : ℝ)^bits)
    δ ≤ X^(4*U)*α ∧ (X^(4*U)*α ≤ 1 → R ≤ X^12) := by
  intro δ R
  have hx : 1 ≤ X := by linarith
  have hx₀ : 0 ≤ X := zero_le_one.trans hx
  have he : 2 / (2 : ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hb : 1 + 2 / (2 : ℝ)^bits ≤ X := by linarith
  have hδ : δ ≤ X^(4*U)*α := by
    by_cases hzero : k = 0
    · subst k
      simp only [δ, zero_mul, Nat.cast_zero, mul_zero]
      positivity
    have hbig : 2 ≤ U := by
      have hpow : 1 ≤ (2 : ℕ)^k := one_le_pow₀ (by decide)
      have := Nat.mul_le_mul (show 1 ≤ k by omega) (Nat.mul_le_mul_left 3 hpow)
      omega
    have hp : ((dim : ℝ)*B)^(k*(3*2^k)) ≤ (X*X)^U := by
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hd hB hB₀ hx₀) _).trans ?_
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hx hx) hk
    calc
      δ ≤ X * (X * (X * (X*X)^U * α)) := by
        unfold δ
        exact mul_le_mul hw (mul_le_mul hb
          (mul_le_mul_of_nonneg_right (mul_le_mul hkX hp (by positivity) hx₀) ha)
          (by positivity) hx₀) (by positivity) hx₀
      _ = X^(3+2*U) * α := by rw [pow_add, pow_mul, sq]; ring
      _ ≤ X^(4*U) * α := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by omega)) ha
  refine ⟨hδ, fun hsmall => ?_⟩
  have h₁ : (2 : ℝ)^(2*U₀+2*M+T+1) + 2 / (2 : ℝ)^bits ≤ 2*X := by linarith
  have h₂ : (2 : ℝ)^M + 2 / (2 : ℝ)^bits ≤ 2*X := by linarith
  have hx₁ : X ≤ X^3 := by simpa using pow_le_pow_right₀ hx (show 1 ≤ (3 : ℕ) by decide)
  have hx₂ : X^2 ≤ X^3 := pow_le_pow_right₀ hx (by decide)
  calc
    R ≤ (X * (X * X) + X * X * (2*X) + 1) + X * (2*X) + 2*X := by
      unfold R
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul hw (mul_le_mul hb hop hop₀ hx₀) (by positivity) hx₀)
        (mul_le_mul (mul_le_mul hr hb (by positivity) hx₀) h₁ (by positivity) (by positivity)))
        (hδ.trans hsmall)) (mul_le_mul hs h₂ (by positivity) hx₀)) h₂
    _ ≤ 8 * X^3 := by linarith
    _ ≤ X^2 * X^3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = X^5 := by ring
    _ ≤ X^12 := pow_le_pow_right₀ hx (by decide)

end Q484.ExtensionsFull
