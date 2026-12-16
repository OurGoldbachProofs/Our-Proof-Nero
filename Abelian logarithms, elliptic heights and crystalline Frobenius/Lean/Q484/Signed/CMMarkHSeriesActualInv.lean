import Q484.Signed.CMMarkHSeriesInv
import Q484.Signed.CMMarkHSeriesValue
import Q484.Signed.CMMarkMixedTaylor
import Q484.Signed.CMMarkMixedTranslate

namespace Q484.Signed
open PowerSeries NumberField
variable {F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem cm_mark_h_series_actual_inv (σ : F →+* K) (b : ℕ → F) (w : F) (x y : K)
    {base : ℕ} {A R S : ℝ}
    (hd : ∀ j, ∃ z : 𝓞 F, ((base^(j+1) : ℕ) : F) * b j = algebraMap (𝓞 F) F z)
    (hA : 0 ≤ A) (hb : ∀ j, ‖σ (b j)‖ ≤ A^(j+1))
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : ‖x‖ ≤ R * (1/2)) (hy : ‖y‖ ≤ S * (1/2))
    (hw : ‖σ w‖ * A * (p : ℝ) * R ≤ 1) (hs : A * (p : ℝ) * S ≤ 1) :
    (∑' t : ℕ × ℕ, σ (cmMarkMixedTaylor (cmMarkMixed b) w 0 t.1 t.2) * (x^t.1 * y^t.2)) *
    (∑' t : ℕ × ℕ, σ (cmMarkMixedTaylor (cmMarkMixed (-b)) w 0 t.1 t.2) * (x^t.1 * y^t.2)) = 1 := by
  have eq (a : ℕ → F) (t : ℕ × ℕ) :
      σ (cmMarkMixedTaylor (cmMarkMixed a) w 0 t.1 t.2) * (x^t.1 * y^t.2) =
        cmHTerm σ (σ w * x) y (cmMarkHSeries (bSeries a)) t := by
    rw [cm_mark_mixed_translate]
    simp only [cmHTerm, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul,
      map_mul, map_pow, mul_pow]
    ring
  have bound (a : ℕ → F)
      (ha : ∀ j, ∃ z : 𝓞 F, ((base^(j+1) : ℕ) : F) * a j = algebraMap (𝓞 F) F z)
      (hn : ∀ j, ‖σ (a j)‖ ≤ A^(j+1)) (t : ℕ × ℕ) :
      ‖cmHTerm σ (σ w * x) y (cmMarkHSeries (bSeries a)) t‖ ≤ (1/2 : ℝ)^(t.1+t.2) := by
    rw [← eq, norm_mul, norm_mul, norm_pow, norm_pow]
    have h := cm_mark_mixed_taylor_norm p σ (cmMarkMixed a) w 0 t.1 t.2 hA hR hS
      (fun i j => (cm_mark_mixed_bounds σ a ha hA hn i j).2) hw hs
    rw [pow_zero] at h
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx t.1)
        (pow_le_pow_left₀ (norm_nonneg _) hy t.2) (by positivity) (by positivity))
        (norm_nonneg _)).trans ?_
    refine le_trans ?_ (mul_le_of_le_one_left (by positivity) h)
    exact le_of_eq (by simp only [pow_add, mul_pow]; ring)
  simp only [eq]
  refine cmHSeries_value_mul σ (σ w * x) y _ _ (bound b hd hb) (bound (-b) ?_ ?_)
    (cmMarkHSeries_mul_neg b)
  · intro j
    obtain ⟨z,hz⟩ := hd j
    exact ⟨-z, by rw [Pi.neg_apply, mul_neg, hz, map_neg]⟩
  · intro j
    simpa only [Pi.neg_apply, map_neg, norm_neg] using hb j

end Q484.Signed
