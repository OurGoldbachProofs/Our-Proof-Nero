import Q484.Height.BernardiExtend

namespace Q484.Height

/-- The two normalizations meet at the common multiple even when neither
of the two subgroups of multiples is contained in the other. -/
theorem bernardi_independent {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]
    (b h h' : G → K) (m m' : ℕ) (hm : 0 < m) (hm' : 0 < m')
    (val : ∀ A, h A = b (m • A) / (m : K)^2)
    (val' : ∀ A, h' A = b (m' • A) / (m' : K)^2)
    (quad : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B)
    (quad' : ∀ A B, h' (A+B) + h' (A-B) = 2*h' A + 2*h' B) :
    h = h' := by
  funext A
  have nm : (m : K)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')
  have nm' : (m' : K)^2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm'.ne')
  have e := (eq_div_iff nm).mp (val (m' • A))
  have e' := (eq_div_iff nm').mp (val' (m • A))
  rw [bernardi_quad_nsmul h quad, smul_comm m m' A] at e
  rw [bernardi_quad_nsmul h' quad'] at e'
  apply mul_left_cancel₀ (mul_ne_zero nm nm')
  linear_combination e - e'

end Q484.Height
