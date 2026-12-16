import Q484.Signed.CMMarkFactorial

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F] {base base' c c' : ℕ} {P : PowerSeries F}

theorem CMFactorial.mono (h : CMFactorial base c P) (hb : base ∣ base') (hc : c ≤ c') :
    CMFactorial base' c' P := by
  intro n
  obtain ⟨m,hm⟩ := mul_dvd_mul (pow_dvd_pow_of_dvd hb n)
    (Nat.factorial_dvd_factorial (Nat.mul_le_mul_right n hc))
  have he := congrArg (fun x : ℕ => (x : F)) hm
  simp only [Nat.cast_mul, Nat.cast_pow] at he
  have hi : IsIntegral ℤ (m : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F (m : ℤ)))
  rw [he, mul_right_comm]
  exact (h n).mul hi

end Q484.Signed
