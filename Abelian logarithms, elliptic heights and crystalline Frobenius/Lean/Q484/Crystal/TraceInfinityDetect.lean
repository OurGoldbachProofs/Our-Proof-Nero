import Q484.Crystal.PDInfinity

namespace Q484.Crystal
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (E : WeierstrassCurve.Affine K)

/-- The parameter X/Y detects the origin over nilpotent thickenings in all characteristics. -/
theorem trace_infinity_detect (z : R) (nil : IsNilpotent z)
    (eq : pdInfinityEq E 0 z = 0) : z = 0 := by
  let a := algebraMap K R E.a₆ * z - algebraMap K R E.a₃
  have h : z = z^2 * a := by
    simp only [pdInfinityEq,mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,add_zero,sub_zero] at eq
    unfold a
    linear_combination eq
  have e (n : ℕ) : z = z^(n+1) * a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        z = z^(n+1) * a^n := ih
        _ = z^n * z * a^n := by rw [pow_succ]
        _ = z^n * (z^2 * a) * a^n := by rw [← h]
        _ = z^(n+1+1) * a^(n+1) := by ring
  obtain ⟨n,hn⟩ := nil
  exact (e n).trans (by rw [pow_succ,hn,zero_mul,zero_mul])

end Q484.Crystal
