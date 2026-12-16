import Q484.Scales.Paper

namespace Q484.ReceivingFull
open Q484.Scales Filter

set_option maxHeartbeats 700000

theorem scale_absorb {P X S H L d t h y z B A C : ℝ}
    (hp : 1 ≤ P) (hx : 1 ≤ X) (hs : 100000 * P * X^3 ≤ S)
    (hh : H ≤ P*X) (hl : L ≤ P*X) (hd : d ≤ P*X) (hd₀ : 0 ≤ d)
    (ht : t ≤ X) (ht₀ : 0 ≤ t) (hc : h ≤ X) (hy : y ≤ X) (hz : z ≤ X)
    (hb : B ≤ P*X) (ha : A ≤ P*X) (hC : C ≤ P*X) :
    let M := S/1000
    1000 ≤ S ∧ P*X ≤ M ∧
    max 0 (B + t * (H + h*d + L)) + Real.log 2 ≤ M * Real.log 2 ∧
    (H + y*d + L + A) / Real.log 2 ≤ M ∧
    (H + z*d + L) / Real.log 2 ≤ M ∧
    A + C ≤ M * Real.log 2 := by
  intro M
  have h₂ : 1/2 ≤ Real.log 2 := by
    have h₂' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h₂'
    norm_num at h₂'
    linarith only [h₂']
  have h₃ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₄ : 0 < Real.log 2 := by linarith only [h₂]
  have hp₀ := zero_le_one.trans hp
  have hx₀ := zero_le_one.trans hx
  have h₅ : 1 ≤ P*X := one_le_mul_of_one_le_of_one_le hp hx
  have h₆ : P*X ≤ P*X^2 := mul_le_mul_of_nonneg_left (by nlinarith only [hx]) hp₀
  have h₇ : P*X^2 ≤ P*X^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hp₀
  have h₈ : 100 * (P*X^3) ≤ M := by unfold M; linarith only [hs]
  have hm : 0 ≤ M := by linarith only [h₅,h₆,h₇,h₈]
  have h₉ := mul_le_mul_of_nonneg_left h₂ hm
  have term {u : ℝ} (hu : u ≤ X) : u*d ≤ P*X^2 := by
    exact (mul_le_mul hu hd hd₀ hx₀).trans_eq (by ring)
  have hh' : t * (H + h*d + L) ≤ 3*(P*X^3) := by
    have h' : H + h*d + L ≤ 3*(P*X^2) := by linarith only [hh,hl,h₆,term hc]
    refine (mul_le_mul_of_nonneg_left h' ht₀).trans ?_
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 3*(P*X^2))).trans_eq (by ring)
  refine ⟨by unfold M at h₈; linarith only [h₅,h₆,h₇,h₈],
    by linarith only [h₅,h₆,h₇,h₈], ?_, (div_le_iff₀ h₄).mpr ?_, (div_le_iff₀ h₄).mpr ?_, ?_⟩
  · rw [← max_add_add_right]
    exact max_le (by linarith only [h₃,h₅,h₆,h₇,h₈,h₉])
      (by linarith only [hb,hh',h₃,h₅,h₆,h₇,h₈,h₉])
  · linarith only [hh,hl,ha,term hy,h₅,h₆,h₇,h₈,h₉]
  · linarith only [hh,hl,term hz,h₅,h₆,h₇,h₈,h₉]
  · linarith only [ha,hC,h₅,h₆,h₇,h₈,h₉]

theorem final_scale {m D : ℕ → ℕ} (scale : PaperScale m D) {a z b : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hb : 3*z+1 ≤ b) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      1 ≤ P ∧ (m i:ℝ) ≤ P ∧ 1 ≤ R^z ∧ 100000 * P * (R^z)^3 ≤ P * R^b := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 100000)] with i hmi hdi hr
  intro R P
  have hR : 100000 ≤ R := hr
  have hR₀ : 1 ≤ R := by linarith only [hR]
  have hm : (1:ℝ) ≤ m i := by exact_mod_cast hmi
  have hd : (1:ℝ) ≤ D i := by exact_mod_cast hdi
  have hp : (m i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hd (by positivity))
  refine ⟨hm.trans hp, hp, Real.one_le_rpow hR₀ hz, ?_⟩
  have hp₀ := (Nat.cast_nonneg _).trans hp
  have hr₀ : 0 < R := zero_lt_one.trans_le hR₀
  calc
    _ ≤ R * P * (R^z)^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR hp₀) (by positivity)
    _ = P * R^(3*z+1) := by
      rw [Real.rpow_add hr₀, Real.rpow_one, mul_comm (3:ℝ) z,
        show R^(z*3) = (R^z)^3 by
          simpa using Real.rpow_mul_natCast hr₀.le z 3]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₀ hb) hp₀

#print axioms scale_absorb
#print axioms final_scale
end Q484.ReceivingFull
