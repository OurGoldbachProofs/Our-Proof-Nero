import Q484.Local.ReceivingCost
import Q484.Local.GroupDenominator
import Q484.Division.ReceivePadic

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Module

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

theorem receiveWeighted (z : F) (H : ℝ)
    (h : FinitePlace.mk (vPrime (NeZero.ne place) v) z ≤
      (2 : ℝ)^receivingCost p H (FinitePlace.mk (vPrime (NeZero.ne place) v))) :
    ‖algebraMap F (receiveField F p place v) z‖ ≤ (2 : ℝ)^H := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
  apply (receive_scale_le F p place v z _ (by positivity : 0 ≤ (2 : ℝ)^H)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine h.trans_eq (congrArg (fun t : ℝ => (2 : ℝ)^t) ?_)
  unfold ballWeight receivingCost
  rw [div_right_comm, div_mul_cancel₀ _ hd, mul_comm]

theorem correctedReceive (z : F) (B T c : ℕ) (b : FinitePlace F → ℝ) (H : ℝ)
    (hb : b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
      receivingCost p H (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (hf : ∀ l : FinitePlace F, l z ≤
      max (l ((2 : F)^B))⁻¹ ((2 : ℝ)^b l * (l ((T.factorial : F)^c))⁻¹)) :
    ‖algebraMap F (receiveField F p place v) z‖ ≤
      max ((2 : ℝ)^B) ((2 : ℝ)^H * (T.factorial : ℝ)^c) := by
  let l := FinitePlace.mk (vPrime (NeZero.ne place) v)
  have aux (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R)
      (hz : ‖algebraMap F (receiveField F p place v) (z * (n : F))‖ ≤ R) :
      ‖algebraMap F (receiveField F p place v) z‖ ≤ R * n := by
    rw [map_mul, map_natCast, norm_mul] at hz
    have hpos : 0 < ‖(n : receiveField F p place v)‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
    exact ((le_div_iff₀ hpos).mpr hz).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (padic_integer_inverse_le p hn) hR)
  rcases le_max_iff.mp (hf l) with h | h
  · apply le_max_of_le_left
    suffices ‖algebraMap F (receiveField F p place v) z‖ ≤ 1 * ((2^B : ℕ) : ℝ) by simpa using this
    apply aux _ (by positivity) _ zero_le_one
    rw [← Real.rpow_zero (2 : ℝ)]
    apply receiveWeighted p place v _ 0
    simp only [receivingCost, mul_zero, Real.rpow_zero]
    change l _ ≤ 1
    rw [Nat.cast_pow, Nat.cast_ofNat, map_mul]
    have hl := l.val.pos (show (2 : F)^B ≠ 0 from pow_ne_zero _ two_ne_zero)
    exact (le_div_iff₀ hl).mp (by rw [one_div]; exact h)
  · apply le_max_of_le_right
    rw [← Nat.cast_pow]
    apply aux _ (pow_pos (Nat.factorial_pos _) _) _ (by positivity)
    apply receiveWeighted p place v _ H
    rw [Nat.cast_pow, map_mul]
    have hl := l.val.pos (show (T.factorial : F)^c ≠ 0 from
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos T).ne'))
    exact ((le_div_iff₀ hl).mp (by rw [div_eq_mul_inv]; exact h)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb)

end Q484.Local
