import Q473Plus.Volume.Toric

namespace Q473Plus.Volume.Cartier

open MvPolynomial

variable {r d : ℕ}

/-- The centre of the coordinate divisor on a monomial chart, as a
contracted ideal on the base. -/
noncomputable def toricCenter (w : Fin r → Fin d → ℕ) (a : Fin d) :
    Ideal (MvPolynomial (Fin r) ℂ) :=
  Ideal.comap (toricMap w (X : Fin d → MvPolynomial (Fin d) ℂ) (fun _ => 1)).toRingHom
    (Ideal.span {X a})

/-- The coordinate hyperplanes containing the centre are exactly those
whose exponent in the distinguished column is positive. -/
theorem X_mem_toricCenter_iff (w : Fin r → Fin d → ℕ) (a : Fin d) (i : Fin r) :
    X i ∈ toricCenter w a ↔ 0 < w i a := by
  unfold toricCenter
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  change (X a : MvPolynomial (Fin d) ℂ) ∣
    toricMap w X (fun _ => 1) (X i) ↔ _
  rw [toricMap_X, toric_factor (S := MvPolynomial (Fin d) ℂ) w X (fun _ => 1) a i,
    one_mul]
  constructor
  · intro hd
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, pow_zero, mul_one] at hd
    let point : Fin d → ℂ := fun j => if j = a then 0 else 1
    have hev := map_dvd (MvPolynomial.eval point) hd
    rw [MvPolynomial.eval_X, map_prod] at hev
    have hprod : (∏ j ∈ Finset.univ.erase a,
        MvPolynomial.eval point ((X j : MvPolynomial (Fin d) ℂ) ^ w i j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [point, (Finset.mem_erase.mp hj).1]
    rw [hprod] at hev
    simp [point] at hev
  · intro h
    exact (dvd_pow_self _ h.ne').trans (dvd_mul_left _ _)

end Q473Plus.Volume.Cartier
