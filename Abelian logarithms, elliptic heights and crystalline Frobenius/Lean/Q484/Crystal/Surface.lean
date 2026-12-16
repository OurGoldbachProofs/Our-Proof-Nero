import Mathlib

namespace Q484.Crystal

open Polynomial

variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K]

/-- Denominator clearing for the surface in lines 3207–3211. -/
lemma surface_clear (x b : R) (f : R[X]) :
    ∃ (n : ℕ) (a : R) (g : R[X]),
      C x ^ n * f = C a + (C x * X - C b) * g := by
  induction f using Polynomial.induction_on' with
  | add f h hf hh =>
    obtain ⟨m, a, g, hg⟩ := hf
    obtain ⟨n, c, k, hk⟩ := hh
    refine ⟨m+n, x^n*a + x^m*c, C x^n*g + C x^m*k, ?_⟩
    rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow]
    calc
      _ = C x^n * (C x^m * f) + C x^m * (C x^n * h) := by ring
      _ = _ := by rw [hg, hk]; ring
  | monomial n a =>
    obtain ⟨g, hg⟩ := sub_dvd_pow_sub_pow (C x * X) (C b) n
    refine ⟨n, a*b^n, C a * g, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rw [mul_pow] at hg
    linear_combination C a * hg

/-- Saturation removes all extra powers of the off-diagonal coordinate. -/
lemma surface_saturate {x b : R} (hx : Prime (C x : R[X]))
    (hb : ¬ x ∣ b) (f : R[X]) (n : ℕ)
    (h : C x * X - C b ∣ C x ^ n * f) : C x * X - C b ∣ f := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    obtain ⟨g, hg⟩ := h
    have hd : C x ∣ (C x * X - C b) * g := ⟨_, hg.symm⟩
    rcases hx.dvd_or_dvd hd with he | he
    · have hc : C x ∣ C b := by
        simpa using dvd_sub (dvd_mul_right (C x) X) he
      apply False.elim
      apply hb
      simpa using (map_dvd (evalRingHom (0 : R)) hc)
    · obtain ⟨k, rfl⟩ := he
      refine ⟨k, mul_left_cancel₀ hx.ne_zero ?_⟩
      rw [hg]
      ring

/-- The kernel after trace elimination. In the application R contains the
independent parameters z,x and the marks, and b = z*(t-z)-d. -/
theorem surface_kernel (i : R →+* K) (hi : Function.Injective i)
    (x b : R) (y : K) (hy : i x * y = i b)
    (hx : Prime (C x : R[X])) (hb : ¬ x ∣ b) :
    RingHom.ker (eval₂RingHom i y) = Ideal.span {C x * X - C b} := by
  have hz : eval₂RingHom i y (C x * X - C b) = 0 := by
    simp [hy]
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    obtain ⟨n, a, g, hg⟩ := surface_clear x b f
    have ha := congrArg (eval₂RingHom i y) hg
    rw [map_mul, hf, mul_zero, map_add, map_mul, hz, zero_mul, add_zero] at ha
    have ha' : a = 0 := hi (by simpa using ha.symm)
    rw [ha', map_zero, zero_add] at hg
    exact surface_saturate hx hb f n ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    rw [map_mul, hz, zero_mul]

end Q484.Crystal
