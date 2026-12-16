import Q484.Height.BernardiLocal

namespace Q484.Height

theorem bernardi_mixed_order (p : ℕ) [Fact p.Prime]
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (red : G →+ H) (d : G → ℤ) (X : G → ℚ)
    (hd : ∀ z, z ≠ 0 → (d z = 0 ↔ red z ≠ 0))
    (P Q : G) (hP : red P = 0) (hQ : red Q ≠ 0)
    (pos : 0 < d P) (pole : padicValRat p (X P) = -2 * d P)
    (integral : 0 ≤ padicValRat p (X Q)) :
    padicValRat p (X Q - X P) =
      d (P+Q) + d (P-Q) - (2 * d P + 2 * d Q) := by
  have away (z : G) (hz : red z ≠ 0) : d z = 0 :=
    (hd z (fun e => hz ((congrArg red e).trans (map_zero red)))).mpr hz
  have a : red (P+Q) ≠ 0 := by rw [map_add, hP, zero_add]; exact hQ
  have b : red (P-Q) ≠ 0 := by rw [map_sub, hP, zero_sub]; exact neg_ne_zero.mpr hQ
  rw [away _ a, away _ b, away _ hQ]
  by_cases h : X Q = 0
  · rw [h, zero_sub, padicValRat.neg]
    omega
  have ne : X P ≠ 0 := by
    intro e
    rw [e, padicValRat.zero] at pole
    omega
  have diff : X Q - X P ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at integral
    omega
  rw [sub_eq_add_neg] at diff ⊢
  have lt : padicValRat p (-X P) < padicValRat p (X Q) := by
    rw [padicValRat.neg]
    omega
  rw [padicValRat.add_eq_min diff h (neg_ne_zero.mpr ne) lt.ne',
    min_eq_right lt.le, padicValRat.neg]
  omega

end Q484.Height
