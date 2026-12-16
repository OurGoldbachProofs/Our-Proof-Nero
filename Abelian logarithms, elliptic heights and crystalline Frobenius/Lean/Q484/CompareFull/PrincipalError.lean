import Q484.MovingCompare.OrbitPrimary
import Q484.Scales.TensorScale

namespace Q484.CompareFull
open Q484.Scales Q484.MovingCompare Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem registerProductError {n : ℕ} {L R B₀ A : ℝ}
    (hR : 8 ≤ R) (hL : R ≤ L) (hn : (n:ℝ) ≤ R)
    (hb : 0 ≤ B₀) (hb' : B₀ ≤ 2^L) (hA : L*R*R*R ≤ A) :
    let ε := (2:ℝ)^(-A)
    (n:ℝ)*ε*(B₀+ε)^(n-1) ≤ (2:ℝ)^(-2*(L*R*R)) := by
  intro ε
  have hr : 1 ≤ R := by linarith
  have hl : 1 ≤ L := hr.trans hL
  have hr0 : 0 < R := by linarith
  have hl0 : 0 < L := by linarith
  have h2 : (0:ℝ) < 2 := by norm_num
  have he : ε ≤ (2:ℝ)^L := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [hA, hl0, show 0 ≤ L*R*R*R by positivity])
  have hn' : (n:ℝ) ≤ (2:ℝ)^L := by
    have hnn : (n:ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast (show n ≤ 2^n from Nat.lt_two_pow_self.le)
    rw [← Real.rpow_natCast] at hnn
    exact hnn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hn.trans hL))
  have hs : B₀+ε ≤ (2:ℝ)^(L+L) := by
    refine (add_le_add hb' he).trans ?_
    rw [← mul_two, Real.rpow_add h2]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl) (by positivity)
  have he0 : 0 ≤ ε := Real.rpow_nonneg h2.le _
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hn' he0)
    (pow_le_pow_left₀ (add_nonneg hb he0) hs (n-1))
    (pow_nonneg (add_nonneg hb he0) _) (by positivity)).trans ?_
  unfold ε
  rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn₁ : ((n-1:ℕ):ℝ) ≤ R := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn
  have h₁ := le_mul_of_one_le_right hl0.le hr
  have h₂ := le_mul_of_one_le_right (show 0 ≤ L*R by positivity) hr
  linarith only [hA, h₁, h₂, hl0, mul_le_mul_of_nonneg_left hn₁ hl0.le,
    mul_le_mul_of_nonneg_left hR (show 0 ≤ L*R*R by positivity)]

/-- The register product and the principal word use the same letter accuracy.
The threshold is uniform in the matrix size and number of registers. -/
theorem principalError {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (u c : ℝ) {T : ℝ} (hT : max u 1 + 3 ≤ T) :
    ∀ᶠ i in atTop,
      let m := seq i
      let R := smoothR m
      let U := auxU k m
      let ε := (2:ℝ)^(-((m:ℝ)*R^T))
      ∀ {dim regs : ℕ} {B₀ B : ℝ}, dim ≤ 2^(U/2) → (regs:ℝ) ≤ (U:ℝ)^c →
        0 ≤ B₀ → B₀ ≤ 2^((m:ℝ)*R^u) → 1 ≤ B → B ≤ 2^((m:ℝ)*R^u) →
        let δ := (regs:ℝ)*ε*(B₀+ε)^(regs-1)
        0 ≤ δ ∧ (dim:ℝ)^(k*(3*2^k)) * (k*(3*2^k)+1:ℕ) *
          (B+δ)^(k*(3*2^k)) * δ ≤
          1 / (2:ℝ)^(gridP U ⌊(m:ℝ)*R⌋₊ + U + 2) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop (k*(3*2^k))),
    ((U_top hk).comp scale.m_top).eventually (eventually_ge_atTop 1),
    (scale.U_R k c (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num),
    (scale.U_R k ((501:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def
      (show (0:ℝ) < 1/128 by norm_num)] with i hm hlen hu hc hlim
  intro m R U ε dim regs B₀ B hdim hregs hb₀ hb₀' hb hb' δ
  have hr : 0 < R := smoothR_pos _
  have hR : 128*(U:ℝ)^501 ≤ R := by
    have hn : 0 ≤ (auxU k (seq i):ℝ)^((501:ℕ):ℝ) := by positivity
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn,
      abs_of_nonneg (smoothR_pos _).le, one_div, inv_mul_eq_div, Real.rpow_natCast] at hlim
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mp hlim
  have hu' : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U from hu)
  have hu₀ : (U:ℝ) ≤ (U:ℝ)^501 := le_self_pow₀ hu' (by decide)
  have hr8 : 8 ≤ R := by linarith only [hu', hu₀, hR]
  have hr1 : 1 ≤ R := by linarith
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hn : (regs:ℝ) ≤ R := by
    rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (smoothR_pos _)] at hc
    exact hregs.trans ((le_abs_self _).trans hc)
  let L := (m:ℝ)*R^(max u 1)
  have hL₀ : (m:ℝ)*R ≤ L := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 (le_max_right u 1)
  have hL : R ≤ L := (le_mul_of_one_le_left hr.le hm1).trans hL₀
  have hl : 0 < L := hr.trans_le hL
  have hW : L ≤ L*R := le_mul_of_one_le_right hl.le hr1
  have hbase : (2:ℝ)^((m:ℝ)*R^u) ≤ 2^L :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left u 1))
        (Nat.cast_nonneg _))
  have hA : L*R*R*R ≤ (m:ℝ)*R^T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 hT) (Nat.cast_nonneg _))
    rw [Real.rpow_add hr, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    unfold L
    exact le_of_eq (by ring)
  have hδ : δ ≤ (2:ℝ)^(-2*(L*R*R)) := registerProductError hr8 hL hn hb₀ (hb₀'.trans hbase) hA
  have hδ₀ : 0 ≤ δ := by unfold δ ε; positivity
  have hδ₁ : δ ≤ (2:ℝ)^L := hδ.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hl, show 0 ≤ L*R*R by positivity]))
  have hs : B+δ ≤ (2:ℝ)^(L*R) := by
    refine (add_le_add (hb'.trans hbase) hδ₁).trans ?_
    rw [← mul_two, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hL, hr8, mul_le_mul_of_nonneg_left hr8 hl.le]
  have hd : (dim:ℝ) ≤ 2^(L*R) := by
    have hd' : dim ≤ 2^U := hdim.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2))
    refine (show (dim:ℝ) ≤ (2:ℝ)^U by exact_mod_cast hd').trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hR, hu₀, hu', hL, hW])
  have hp := (orbit_grid_p (show 1 ≤ U from hu) (by linarith only [hR,hu₀,hu'] :
      16*(U:ℝ)^501 ≤ R) (hL.trans hW)
      ((Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*R)).trans (hL₀.trans hW))).2.1
  refine ⟨hδ₀, orbit_principal_loss hu hlen (hr1.trans (hL.trans hW)) hd hb hs hδ₀ hδ ?_ hp⟩
  rw [mul_comm _ (L*R)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hR,hu₀,hu']) (by positivity)

end Q484.CompareFull
