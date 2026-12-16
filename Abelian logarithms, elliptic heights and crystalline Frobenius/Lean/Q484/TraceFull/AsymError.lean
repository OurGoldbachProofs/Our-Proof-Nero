import Q484.Scales.Paper

namespace Q484.TraceFull
open Q484.Scales Filter

/-- A single additional power of the radius absorbs the conversion from
coordinate accuracy to Frobenius accuracy, uniformly in the readout. -/
theorem modelErrorPoint {P R β η : ℝ} {d u : ℕ} (hp : 1 ≤ P) (hr : 4 ≤ R)
    (hu : (u:ℝ) ≤ R) (hβ : 0 < β) (hη : 0 ≤ η) (hd : d ≤ 2^(3*u)) :
    Real.sqrt d * (2:ℝ)^(-(P * R^(β+η+5))) ≤ (2:ℝ)^(-(P * R^(β+η+4))) := by
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hs : Real.sqrt d ≤ (2:ℝ)^(((3*u:ℕ):ℝ)) := by
    rw [Real.rpow_natCast]
    apply Real.sqrt_le_iff.mpr
    have hh : 1 ≤ (2:ℝ)^(3*u) := one_le_pow₀ (by norm_num)
    exact ⟨by positivity,(show (d:ℝ) ≤ (2:ℝ)^(3*u) by exact_mod_cast hd).trans
      (le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0))⟩
  refine (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ (2:ℝ)^(-(P * R^(β+η+5))))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hl : R ≤ P * R^(β+η+4) :=
    (Real.rpow_one R).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1:ℝ) ≤ β+η+4)).trans
        (le_mul_of_one_le_left (by positivity) hp))
  have hx := mul_le_mul_of_nonneg_left hr (h0.le.trans hl)
  rw [show β+η+5 = β+η+4+1 by ring, Real.rpow_add h0, Real.rpow_one, ← mul_assoc]
  push_cast
  linarith only [hu,hl,hx]

theorem asymError {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a β η : ℝ} (ha : 0 < a) (hβ : 0 < β) (hη : 0 ≤ η) :
    ∀ᶠ i in atTop, ∀ d : ℕ, d ≤ 2^(3*auxU k (m i)) →
      Real.sqrt d * (2:ℝ)^(-(precision a (m i) (D i) * smoothR (m i)^(β+η+5))) ≤
        (2:ℝ)^(-(precision a (m i) (D i) * smoothR (m i)^(β+η+4))) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 4),
    (h.U_R k 1 one_pos).bound one_pos] with i hm hD hr hu
  have hp : 1 ≤ precision a (m i) (D i) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hu' : (auxU k (m i):ℝ) ≤ smoothR (m i) := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,
      abs_of_pos (smoothR_pos _),one_mul] using hu
  exact fun _ hd => modelErrorPoint hp hr hu' hβ hη hd

end Q484.TraceFull
