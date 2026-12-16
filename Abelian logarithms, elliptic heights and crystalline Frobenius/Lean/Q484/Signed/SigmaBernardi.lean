import Q484.Signed.SigmaIdentity

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K] {T : PowerSeries K}

theorem sigmaCurv_cleared_mul {a b u v : PowerSeries K}
    (ha : T * sigmaCurv a = u * a^2) (hb : T * sigmaCurv b = v * b^2) :
    T * sigmaCurv (a*b) = (u+v) * (a*b)^2 := by
  rw [sigmaCurv_mul]
  linear_combination b^2 * ha + a^2 * hb

theorem sigmaCurv_cleared_pow {a u : PowerSeries K}
    (ha : T * sigmaCurv a = u * a^2) (n : ℕ) :
    T * sigmaCurv (a^n) = (n * u) * (a^n)^2 := by
  induction n with
  | zero =>
    have h : derivative (1 : PowerSeries K) = 0 := by
      simp
    simp [sigmaCurv,h]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact sigmaCurv_cleared_mul ih ha

/-- R = N / D can have a pole at the origin. Only the regular product
B = R σ_i^(2n) is used as an element of the completed local ring. -/
theorem sigmaCurv_bernardi {F G N D B U V P Q : PowerSeries K} {n : ℕ}
    (hf : T * sigmaCurv F = U * F^2) (hg : T * sigmaCurv G = V * G^2)
    (hn : T * sigmaCurv N = P * N^2) (hd : T * sigmaCurv D = Q * D^2)
    (hD : D ≠ 0) (hB : B * D = N * G^(2*n)) :
    T * sigmaCurv (F^2) = (2 * U) * (F^2)^2 ∧
    T * sigmaCurv B = (P + (2 * (n : PowerSeries K)) * V - Q) * B^2 := by
  refine ⟨by simpa using sigmaCurv_cleared_pow hf 2, ?_⟩
  have h := sigmaCurv_cleared_mul hn (sigmaCurv_cleared_pow hg (2*n))
  rw [← hB, sigmaCurv_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hD)
  linear_combination h - B^2 * hd

end Q484.Signed
