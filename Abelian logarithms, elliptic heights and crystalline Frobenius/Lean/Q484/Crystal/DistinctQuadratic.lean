import Mathlib

namespace Q484.Crystal
open Module

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

theorem quadraticCoordinates (hl : finrank ℚ L = 2) (y : L)
    (hy : ∀ q : ℚ, y ≠ algebraMap ℚ L q) (x : L) :
    ∃ r s : ℚ, algebraMap ℚ L r + algebraMap ℚ L s * y = x := by
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega : 0 < finrank ℚ L)
  let f : (ℚ × ℚ) →ₗ[ℚ] L :=
    (Algebra.linearMap ℚ L).comp (LinearMap.fst ℚ ℚ ℚ) +
      (LinearMap.snd ℚ ℚ ℚ).smulRight y
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨r,s⟩ h
    change algebraMap ℚ L r + s • y = 0 at h
    rw [Algebra.smul_def] at h
    by_cases hs : s = 0
    · subst s
      rw [map_zero, zero_mul, add_zero] at h
      have hr := (algebraMap ℚ L).injective (h.trans (map_zero _).symm)
      subst r
      rfl
    · exfalso
      apply hy (-r/s)
      rw [map_div₀, map_neg]
      have hn : algebraMap ℚ L s ≠ 0 := by
        simpa using (algebraMap ℚ L).injective.ne hs
      apply (eq_div_iff hn).mpr
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_right h
  have hf : finrank ℚ (ℚ × ℚ) = finrank ℚ L := by rw [Module.finrank_prod, hl]; simp
  obtain ⟨⟨r,s⟩,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp inj x
  exact ⟨r,s,by change algebraMap ℚ L r + s • y = x at h; rwa [Algebra.smul_def] at h⟩

theorem distinctQuadratic (hl : finrank ℚ L = 2) (x : K) (y : L) (a b : ℚ)
    (hx : ∀ q : ℚ, x ≠ algebraMap ℚ K q) (hy : ∀ q : ℚ, y ≠ algebraMap ℚ L q)
    (ha : x^2 = algebraMap ℚ K a) (hb : y^2 = algebraMap ℚ L b)
    (hne : ¬ IsSquare (a/b)) : IsEmpty (K ≃ₐ[ℚ] L) := by
  constructor
  intro e
  obtain ⟨r,s,h⟩ := quadraticCoordinates hl y hy (e x)
  have hs : s ≠ 0 := by
    intro hz
    apply hx r
    apply e.injective
    simpa [hz] using h.symm
  have he : (algebraMap ℚ L r + algebraMap ℚ L s * y)^2 = algebraMap ℚ L a := by
    rw [h, ← map_pow, ha, e.commutes]
  have hr : r = 0 := by
    by_contra hr
    apply hy ((a-r^2-s^2*b)/(2*r*s))
    rw [map_div₀]
    have hn : algebraMap ℚ L (2*r*s) ≠ 0 := by
      simpa only [map_zero] using (algebraMap ℚ L).injective.ne
        (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hr) hs)
    apply (eq_div_iff hn).mpr
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    linear_combination he - (algebraMap ℚ L s)^2 * hb
  have hab : a = s^2*b := by
    apply (algebraMap ℚ L).injective
    rw [hr, map_zero, zero_add, mul_pow, hb] at he
    rw [map_mul, map_pow, he]
  have hn : b ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  apply hne
  exact ⟨s, by rw [hab, mul_div_cancel_right₀ _ hn, pow_two]⟩

end Q484.Crystal
