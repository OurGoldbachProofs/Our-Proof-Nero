import Q484.Scales.CoordinateSize
import Q484.Scales.Absorption

namespace Q484.Upper
open Q484.Scales Filter
set_option maxHeartbeats 1000000

theorem nodeSizeEnvelope {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 41 ≤ z) (c : ℕ) :
    ∀ᶠ j in atTop,
      let m := seq j
      let R := smoothR m
      let L := (1+⌈(X m)^3⌉₊)^k
      ((m^k : ℕ):ℝ) ≤ (2:ℝ)^(R^z) ∧
      ((k*⌈(X m)^3⌉₊ : ℕ):ℝ) ≤ R^z ∧
      (jetOrder m:ℝ) ≤ (m:ℝ)*R^z ∧
      (L:ℝ) ≤ (2:ℝ)^(R^z) ∧
      ((m^(c*L) : ℕ):ℝ) ≤ (2:ℝ)^((m:ℝ)*R^z) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (coordinate_half hk k),
    scale.m_top.eventually (coordinate_half_varying hk k),
    scale.m_top.eventually (coordinate_half_varying hk c),
    scale.jet_order, (scale.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def
      (show (0:ℝ) < 1 by norm_num)] with j hm hr hmod hv hw hj hu
  intro m R L
  have hr2 : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hm2 : 2 ≤ m := hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hu' : (auxU k m:ℝ) ≤ R := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (smoothR_pos _), one_mul] using hu
  have hR : R ≤ R^z := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr1 (show (1:ℝ) ≤ z by linarith)
  have he : k*L ≤ auxU k m / 2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact (Nat.pow_le_pow_left hm2 _).trans hv
  have he' : ((auxU k m / 2 : ℕ):ℝ) ≤ R^z :=
    (Nat.cast_le.mpr (Nat.div_le_self _ 2)).trans (hu'.trans hR)
  have hpow : ((2^(auxU k m / 2) : ℕ):ℝ) ≤ (2:ℝ)^(R^z) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he'
  refine ⟨(Nat.cast_le.mpr hmod).trans hpow, ?_, hj.2.trans ?_, ?_, ?_⟩
  · have hl : ⌈(X m)^3⌉₊ ≤ L := by
      exact (Nat.le_add_left _ 1).trans (Nat.le_self_pow hk.ne' _)
    exact (Nat.cast_le.mpr ((Nat.mul_le_mul_left k hl).trans he)).trans he'
  · have hrz : R^(41:ℕ) ≤ R^z := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num; exact hz)
    change 2*(m:ℝ)*R^40 ≤ (m:ℝ)*R^z
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrz (Nat.cast_nonneg _))
    rw [pow_succ R 40]
    nlinarith only [mul_le_mul_of_nonneg_right hr2
      (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  · have hl : L ≤ auxU k m / 2 := (Nat.le_mul_of_pos_left L hk).trans he
    exact (Nat.cast_le.mpr (hl.trans (Nat.lt_two_pow_self.le))).trans hpow
  · exact ((Nat.cast_le.mpr hw).trans hpow).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith : 0 ≤ R) _) hm1))

theorem nodeRegisterEnvelope {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 41 ≤ z) (d : ℕ) :
    ∀ᶠ j in atTop, ((k*(⌈(X (seq j))^3⌉₊*d) : ℕ):ℝ) ≤ (smoothR (seq j))^z := by
  filter_upwards [nodeSizeEnvelope scale (show 0 < k*(d+1) by positivity) hz 0] with j h
  refine (Nat.cast_le.mpr ?_).trans h.2.1
  rw [← mul_assoc, mul_right_comm k _ d]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (Nat.le_succ d))

end Q484.Upper

