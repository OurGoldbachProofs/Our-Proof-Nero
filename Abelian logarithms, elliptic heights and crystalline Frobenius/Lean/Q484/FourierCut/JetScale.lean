import Q484.Arch.Bits
import Q484.Arch.Cutoff
import Q484.Scales.PhysicalLimit

namespace Q484.FourierCut
open Filter Q484.Arch Q484.Scales

private theorem jet_chart_bits {P x s : ℝ} {H t e J d : ℕ}
    (hp : 1 ≤ P) (hx : 4 ≤ x) (hs : 0 ≤ s)
    (ht : (t : ℝ) ≤ x) (he : (e : ℝ) + 3 ≤ x)
    (hh : (H : ℝ) ≤ P * x ^ s) (hj : (J : ℝ) ≤ P * x ^ s) (hd : (d : ℝ) ≤ P) :
    H + t * (e + 3) * (J + d) ≤ ⌈P * x ^ (s + 3)⌉₊ ∧
    J + d < ⌈P * x ^ (s + 3)⌉₊ := by
  have hx' : 0 < x := by linarith
  have hp' : 0 < P := by linarith
  have hs' : 1 ≤ x ^ s := Real.one_le_rpow (by linarith) hs
  have hl : P ≤ P * x ^ s := le_mul_of_one_le_right hp'.le hs'
  have h2 : 1 ≤ x ^ 2 := one_le_pow₀ (by linarith)
  have h3 : P * x ^ s ≤ P * x ^ s * x ^ 2 := le_mul_of_one_le_right (by positivity) h2
  have hu : 4 * (P * x ^ s * x ^ 2) ≤ (⌈P * x ^ (s + 3)⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.rpow_add hx', Real.rpow_ofNat]
    exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ P * x ^ s * x ^ 2)).trans_eq
      (by ring)
  have hm : (t : ℝ) * (e + 3 : ℝ) * (J + d : ℝ) ≤ x * x * (2 * (P * x ^ s)) := by
    exact mul_le_mul (mul_le_mul ht he (by positivity) hx'.le) (by linarith)
      (by positivity) (by positivity)
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith
  · apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith

set_option maxHeartbeats 1200000

theorem jet_chart_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {a s T c : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hT : 0 ≤ T) (hc : 0 ≤ c)
    {l : ℕ} (hk : 2 ≤ l) (d e k : ℕ) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let P := precision a (m i) (D i)
      let q := ⌈P * x ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * x ^ (s + T + (k : ℝ) + 70 + c + 1)⌉₊
      ∀ (H J : ℕ) (K η ρ : ℝ), (H : ℝ) ≤ P * x ^ s → J ≤ m i * ⌈x⌉₊ ^ (k + 65) →
        1 ≤ K → K ≤ (m i : ℝ) ^ e → (x ^ c)⁻¹ ≤ η → (x ^ c)⁻¹ ≤ ρ →
        0 < L ∧ 0 < ⌊x⌋₊ ∧ L * ⌊x⌋₊ ^ 40 ≤ m i ^ l ∧ L ≤ m i ^ 2 ∧
        8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L ∧
        (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ q ∧
        q ≤ q ∧ J + d < q := by
  filter_upwards [fourier_cutoff h ha (show 0 ≤ s + T + (k : ℝ) + 70 by positivity) hc
      (show (0 : ℝ) ≤ 3 by norm_num) hk, h.physical_limit (show 0 < l by omega),
    (h.U_R l 1 zero_lt_one).def zero_lt_one,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 4),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop ((e : ℝ) + 3)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop ((2 : ℝ)^(k + 65))),
    h.m_top.eventually (eventually_ge_atTop (d + 5)),
    h.D_top.eventually (eventually_ge_atTop 1)] with i hcut hv ht hx he htwo hm hD
  intro x P q L H J K η ρ hh hj hK hu hη hρ
  have hx' : 0 < x := smoothR_pos _
  have hp : (m i : ℝ) ≤ P := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hp' : 1 ≤ P := le_trans (by exact_mod_cast (show 1 ≤ m i by omega)) hp
  have hd : (d : ℝ) ≤ P := le_trans (by exact_mod_cast (show d ≤ m i by omega)) hp
  have ht' : (auxU l (m i) : ℝ) ≤ x := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos (m i)), one_mul] using ht
  have hm' : 5 ≤ m i := by omega
  have hpow : (m i : ℝ) ≤ 2 ^ auxU l (m i) := by
    exact_mod_cast (show m i ≤ 2 ^ auxU l (m i) from
      (le_self_pow₀ (by omega : 1 ≤ m i) (by decide : (20 : ℕ) ≠ 0)).trans hv.2.2)
  change 4 ≤ x at hx
  change (2 : ℝ)^(k + 65) ≤ x at htwo
  have hx1 : 1 ≤ x := by linarith
  have hceil : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    linarith [Nat.ceil_lt_add_one hx'.le]
  have hj' : (J : ℝ) ≤ P * x ^ (s + T + (k : ℝ) + 67) := by
    have hjr : (J : ℝ) ≤ (m i : ℝ) * (⌈x⌉₊ : ℝ)^(k+65) := by exact_mod_cast hj
    refine hjr.trans (mul_le_mul hp ?_ (by positivity) (by linarith))
    calc
      _ ≤ (2 * x)^(k + 65) := pow_le_pow_left₀ (by positivity) hceil _
      _ = (2 : ℝ)^(k + 65) * x^(k + 65) := mul_pow _ _ _
      _ ≤ x * x^(k + 65) := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = x ^ ((k + 65 + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact (pow_succ' x (k + 65)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hh' : (H : ℝ) ≤ P * x ^ (s + T + (k : ℝ) + 67) :=
    hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by linarith))
  have hboth := jet_chart_bits hp' hx (show 0 ≤ s + T + (k : ℝ) + 67 by positivity)
    ht' he hh' hj' hd
  rw [show s + T + (k : ℝ) + 67 + 3 = s + T + (k : ℝ) + 70 by ring] at hboth
  obtain ⟨hbits, hdim⟩ := hboth
  refine ⟨hcut.2.1, hcut.1, hcut.2.2.2.1, hcut.2.2.1, ?_, ?_, le_rfl, hdim⟩
  · have hr : 0 < (x ^ c)⁻¹ := by positivity
    refine le_trans ?_ hcut.2.2.2.2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (add_le_add (div_le_div_of_nonneg_left (by positivity : 0 ≤ (q : ℝ)) hr hρ)
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (q : ℝ)) hr hη)).trans_eq ?_
    rw [← add_div]
    ring
  · exact (shell_bits hm' hpow hcut.2.2.1 (zero_le_one.trans hK) hu).trans
      (pow_le_pow_right₀ (by norm_num) hbits)

end Q484.FourierCut

