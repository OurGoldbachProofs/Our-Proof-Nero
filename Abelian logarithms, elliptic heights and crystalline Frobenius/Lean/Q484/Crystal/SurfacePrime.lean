import Q484.Crystal.Surface

namespace Q484.Crystal

open Polynomial

variable {S K : Type*} [CommRing S] [IsDomain S] [CommRing K]

lemma surface_prime_X : Prime (C (X : S[X]) : Polynomial (S[X])) := by
  exact Polynomial.prime_C_iff.mpr Polynomial.prime_X

lemma surface_X_not_dvd {b : S} (hb : b ≠ 0) : ¬ (X : S[X]) ∣ C b := by
  rintro ⟨g, hg⟩
  apply hb
  simpa using congrArg (evalRingHom (0 : S)) hg

theorem surface_kernel_X (i : S[X] →+* K) (hi : Function.Injective i)
    (b : S) (hb : b ≠ 0) (y : K) (hy : i X * y = i (C b)) :
    RingHom.ker (eval₂RingHom i y) = Ideal.span {C X * X - C (C b)} :=
  surface_kernel i hi X (C b) y hy surface_prime_X (surface_X_not_dvd hb)

/-- The coefficient of z² is -1 independently of the trace and determinant. -/
lemma surface_quadratic_ne_zero (t d : S) :
    (X : S[X]) * (C t - X) - C d ≠ 0 := by
  intro h
  rw [mul_sub, ← sq] at h
  have hc := congrArg (fun f : S[X] => f.coeff 2) h
  simp [coeff_sub, coeff_X_mul, coeff_X_pow, coeff_C] at hc

theorem surface_trace_det_kernel (i : Polynomial (S[X]) →+* K)
    (hi : Function.Injective i) (t d : S) (y : K)
    (hy : i X * y = i (C (X * (C t - X) - C d))) :
    RingHom.ker (eval₂RingHom i y) =
      Ideal.span {C X * X - C (C (X * (C t - X) - C d))} :=
  surface_kernel_X i hi _ (surface_quadratic_ne_zero t d) y hy

end Q484.Crystal
