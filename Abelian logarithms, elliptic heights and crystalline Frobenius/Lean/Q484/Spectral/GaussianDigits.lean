import Q484.Spectral.GaussianMass

namespace Q484.Spectral
open Polynomial

private theorem signedBit (a : ℤ) (n : ℕ) (ha : |a| < 2^(n+1)) :
    ∃ q : ℤ, |q| < 2^n ∧ |a-2*q| ≤ 1 := by
  rw [pow_succ, abs_lt] at ha
  by_cases h : 0 ≤ a
  · exact ⟨a/2, abs_lt.mpr (by omega), abs_le.mpr (by omega)⟩
  · exact ⟨-((-a)/2), abs_lt.mpr (by omega), abs_le.mpr (by omega)⟩

theorem gaussianDigits (n : ℕ) (a b : ℤ) (ha : |a| < 2^n) (hb : |b| < 2^n) :
    ∃ p : GaussianInt[X], eval₂RingHom gaussianPlus (2 : ℂ) p = (a : ℂ) + b * Complex.I ∧
      (∀ k ≥ n, p.coeff k = 0) ∧
      ∀ k, |(p.coeff k).re| ≤ 1 ∧ |(p.coeff k).im| ≤ 1 := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, abs_lt] at ha hb
    have h : a = 0 := by omega
    have h' : b = 0 := by omega
    refine ⟨0, by simp [h,h'], by simp, ?_⟩
    intro k
    rw [coeff_zero]
    change |(0 : ℤ)| ≤ 1 ∧ |(0 : ℤ)| ≤ 1
    norm_num
  | succ n ih =>
    obtain ⟨u, hu, ha'⟩ := signedBit a n ha
    obtain ⟨v, hv, hb'⟩ := signedBit b n hb
    obtain ⟨p, hp, hs, hd⟩ := ih u v hu hv
    let t : GaussianInt := ⟨a-2*u,b-2*v⟩
    refine ⟨C t + p * X, ?_, ?_, ?_⟩
    · have hc : eval₂RingHom gaussianPlus (2 : ℂ) (C t) = gaussianPlus t := eval₂_C _ _
      have hx : eval₂RingHom gaussianPlus (2 : ℂ) X = 2 := eval₂_X _ _
      rw [map_add, map_mul, hc, hx, hp]
      change (((a-2*u : ℤ) : ℂ) + ((b-2*v : ℤ) : ℂ) * Complex.I) + _ = _
      push_cast
      ring
    · rintro (_|k) hk
      · omega
      · simp [coeff_mul_X, hs k (by omega)]
    · rintro (_|k)
      · simpa using (show |t.re| ≤ 1 ∧ |t.im| ≤ 1 from ⟨ha', hb'⟩)
      · simpa [coeff_mul_X] using hd k

theorem gaussianDigits_mass (n : ℕ) (p : GaussianInt[X])
    (hs : ∀ k ≥ n, p.coeff k = 0)
    (hd : ∀ k, |(p.coeff k).re| ≤ 1 ∧ |(p.coeff k).im| ≤ 1) :
    p.natDegree ≤ n ∧ gaussianMass p ≤ 2*(n : ℝ) := by
  have hsub : p.support ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr (lt_of_not_ge fun h => mem_support_iff.mp hk (hs k h))
  constructor
  · by_cases hp : p = 0
    · simp [hp]
    · exact (Finset.mem_range.mp (hsub (natDegree_mem_support_of_ne_zero hp))).le
  · have bound (k : ℕ) : ‖gaussianPlus (p.coeff k)‖ ≤ 2 := by
      change ‖((p.coeff k).re : ℂ) + (p.coeff k).im * Complex.I‖ ≤ 2
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
      have h := add_le_add (hd k).1 (hd k).2
      norm_num at h
      exact_mod_cast h
    unfold gaussianMass
    refine (Finset.sum_le_sum (fun i _ => bound i)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num)

private theorem roundedCoordinate (x : ℝ) (b k : ℕ) (hx : |x| ≤ 2^k) :
    ∃ a : ℤ, |a| < 2^(b+k+1) ∧ |x * 2^b - a| ≤ 1/2 := by
  let a := ⌊x * 2^b + 1/2⌋
  have he : |x * 2^b - (a : ℝ)| ≤ 1/2 := by
    have hl : (a : ℝ) ≤ x * 2^b + 1/2 := Int.floor_le _
    have hu : x * 2^b + 1/2 < (a : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨a, ?_, he⟩
  have h : |x * 2^b| ≤ 2^(b+k) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^b), pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h1 : (1 : ℝ) ≤ 2^(b+k) := one_le_pow₀ (by norm_num)
  have h2 : |(a : ℝ)| < 2^(b+k+1) := by
    rw [pow_succ, abs_lt]
    rw [abs_le] at he h
    constructor <;> linarith
  exact_mod_cast h2

theorem gaussianApproximation (z : ℂ) (b k : ℕ) (hz : ‖z‖ ≤ 2^k) :
    ∃ p : GaussianInt[X], p.natDegree ≤ b+k+1 ∧
      gaussianMass p ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
      (∀ i, |(p.coeff i).re| ≤ 1 ∧ |(p.coeff i).im| ≤ 1) ∧
      ‖z - gaussianEval gaussianPlus b 2 p‖ ≤ 1 / 2^b := by
  obtain ⟨a, ha, ha'⟩ := roundedCoordinate z.re b k ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨c, hc, hc'⟩ := roundedCoordinate z.im b k ((Complex.abs_im_le_norm z).trans hz)
  obtain ⟨p, hp, hs, hd⟩ := gaussianDigits (b+k+1) a c ha hc
  obtain ⟨hdeg, hm⟩ := gaussianDigits_mass _ _ hs hd
  refine ⟨p, hdeg, hm, hd, ?_⟩
  rw [gaussianEval, hp, zpow_neg, zpow_natCast, inv_mul_eq_div,
    ← mul_div_cancel_right₀ z (pow_ne_zero b (by norm_num : (2 : ℂ) ≠ 0)), ← sub_div, norm_div]
  have h : ‖z * 2^b - ((a : ℂ) + c * Complex.I)‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have he : (2 : ℂ)^b = ((2^b : ℝ) : ℂ) := by push_cast; rfl
    have hre : ((2 : ℂ)^b).re = 2^b := by rw [he, Complex.ofReal_re]
    have him : ((2 : ℂ)^b).im = 0 := by rw [he, Complex.ofReal_im]
    simp [hre, him]
    linarith
  rw [norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right h (by positivity)

end Q484.Spectral
