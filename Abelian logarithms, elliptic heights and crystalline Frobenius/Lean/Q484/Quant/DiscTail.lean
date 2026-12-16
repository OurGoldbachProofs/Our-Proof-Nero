import Q484.Scales.CriterionTail
import Q484.Scales.PhysicalLimit

namespace Q484.Quant
open Filter Q484.Scales

private theorem paired_round_loss {rows count entry : ℝ} {a b d M r w : ℕ}
    (_hrows : 0 ≤ rows) (hr : rows ≤ (2:ℝ)^a)
    (hcount : 0 ≤ count) (hc : count ≤ (2:ℝ)^a)
    (hentry : 0 ≤ entry) (he : entry ≤ (2:ℝ)^b)
    (hd : d ≤ a) (hcost : a+a+a+2+b*d ≤ M) (hbits : M ≤ r) (hw : w ≤ r-M) :
    rows * (2 * (count * ((d:ℝ) * (2 / (2:ℝ)^r) * entry^d))) ≤ 1 / (2:ℝ)^w := by
  have hd' : (d:ℝ) ≤ (2:ℝ)^a := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self (n := a)).le
  have hp : 0 < (2:ℝ)^r := by positivity
  calc
    _ ≤ (2:ℝ)^a * (2 * ((2:ℝ)^a * ((2:ℝ)^a * (2 / (2:ℝ)^r) * ((2:ℝ)^b)^d))) := by
      gcongr
    _ = (2:ℝ)^(a+a+a+2+b*d) / (2:ℝ)^r := by
      simp only [pow_add, pow_mul]
      ring
    _ ≤ (2:ℝ)^M / (2:ℝ)^r := div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hcost) hp.le
    _ ≤ 1 / (2:ℝ)^w := by
      rw [div_le_div_iff₀ hp (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem paired_digit_mass {count : ℝ} {a U d M : ℕ}
    (hcount : 0 ≤ count) (hc : count ≤ (2:ℝ)^a)
    (hcost : a + (U+3)*d ≤ M) :
    count * (2 * (2 * ((2^U:ℕ):ℝ) + 1))^d ≤ (2:ℝ)^M := by
  have h : 2 * (2 * ((2^U:ℕ):ℝ) + 1) ≤ (2:ℝ)^(U+3) := by
    push_cast
    rw [pow_add]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := U)]
  calc
    _ ≤ (2:ℝ)^a * ((2:ℝ)^(U+3))^d := by gcongr
    _ = (2:ℝ)^(a + (U+3)*d) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcost

private theorem small_U_power {m D : ℕ → ℕ} (h : PaperScale m D) (k e : ℕ) :
    ∀ᶠ i in atTop, 8 * (auxU k (m i)) ^ e ≤ m i := by
  have hU := ((h.U_R k (e:ℝ) zero_lt_one).trans
    (h.R_D 1 zero_lt_one)).trans (h.D_m 1 zero_lt_one)
  filter_upwards [hU.def (show (0:ℝ) < 1/8 by norm_num)] with i hu
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (auxU k (m i):ℝ)^e), Nat.abs_cast] at hu
  have hle : 8 * (auxU k (m i):ℝ)^e ≤ m i := by linarith
  exact_mod_cast hle

theorem disc_tail {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (e g w : ℕ) :
    ∀ᶠ i in atTop, let U := auxU k (m i);
      ∀ r : ℕ, (m i)^(g+3) ≤ r → r ≤ 2^U →
      ∀ (rows count entry : ℝ) (d : ℕ), 0 ≤ rows → rows ≤ (2:ℝ)^(U^e) →
        0 ≤ count → count ≤ (2:ℝ)^(U^e) → 0 ≤ entry → entry ≤ (2:ℝ)^((m i)^g) →
        d ≤ U^e →
        rows * (2 * (count * ((d:ℝ) * (2 / (2:ℝ)^r) * entry^d))) +
        rows * (2 * (count * (2 * (2 * (r:ℝ) + 1))^d) / (2:ℝ)^(m i)) ≤
          (2:ℝ)^(-((U:ℝ)^w)) := by
  filter_upwards [small_U_power h k (e+2), small_U_power h k w,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8),
    h.m_top.eventually (eventually_ge_atTop 8)] with i ht hw h8 hm
  intro U r hrl hru rows count entry d hrows hr hcount hc hentry he hd
  have h8' : 8 ≤ U := h8
  have h1 : 1 ≤ U := by omega
  have ht' : 8 * U^(e+2) ≤ m i := ht
  have hw' : 8 * U^w ≤ m i := hw
  have h2 : U ^ e ≤ m i :=
    (Nat.pow_le_pow_right h1 (by omega : e ≤ e+2)).trans (by omega)
  have hmass : U^e + (U+3)*d ≤ U^(e+2) := by
    have hh : U + 4 ≤ U^2 := by nlinarith only [h8']
    calc
      _ ≤ U^e + (U+3)*U^e := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
      _ = U^e * (U+4) := by ring
      _ ≤ U^e * U^2 := Nat.mul_le_mul_left _ hh
      _ = _ := (pow_add _ _ _).symm
  have hcost : U^e + U^e + U^e + 2 + (m i)^g * d ≤ (m i)^(g+2) := by
    have h3 : m i ≤ (m i)^g * m i := le_mul_of_one_le_left (by omega) (one_le_pow₀ (by omega))
    have h4 := Nat.mul_le_mul_left ((m i)^g * m i) hm
    have h5 := Nat.mul_le_mul_left ((m i)^g) (hd.trans h2)
    rw [pow_succ, pow_succ]
    omega
  have hm' : 1 ≤ m i := by omega
  have hbig : m i ≤ (m i)^(g+2) := by
    simpa using Nat.pow_le_pow_right hm' (show 1 ≤ g+2 by omega)
  have hr' : (m i)^(g+2) + m i ≤ r := by
    have hmul := Nat.mul_le_mul_left ((m i)^(g+2)) hm
    rw [pow_succ] at hrl
    omega
  have hl := paired_round_loss hrows hr hcount hc hentry he hd hcost
    (show (m i)^(g+2) ≤ r by omega) (show U^w+1 ≤ r-(m i)^(g+2) by omega)
  have hdigit : count * (2 * (2 * (r:ℝ) + 1))^d ≤ (2:ℝ)^(U^(e+2)) := by
    apply le_trans _ (paired_digit_mass hcount hc hmass)
    gcongr
  have hh := hr.trans (pow_le_pow_right₀ (by norm_num)
    (Nat.pow_le_pow_right h1 (by omega : e ≤ e+2)))
  conv_rhs => rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Nat.cast_pow,
    Real.rpow_natCast, ← one_div]
  exact criterion_paired_tail hrows hh hdigit hl (by omega)

theorem disc_tail_polynomial {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (e g w : ℕ) :
    ∀ᶠ i in atTop, let U := auxU k (m i); let r := (m i)^(g+3);
      ∀ (rows count entry : ℝ) (d : ℕ), 0 ≤ rows → rows ≤ (2:ℝ)^(U^e) →
        0 ≤ count → count ≤ (2:ℝ)^(U^e) → 0 ≤ entry → entry ≤ (2:ℝ)^((m i)^g) →
        d ≤ U^e →
        rows * (2 * (count * ((d:ℝ) * (2 / (2:ℝ)^r) * entry^d))) +
        rows * (2 * (count * (2 * (2 * (r:ℝ) + 1))^d) / (2:ℝ)^(m i)) ≤
          (2:ℝ)^(-((U:ℝ)^w)) := by
  filter_upwards [disc_tail h hk e g w, h.m_top.eventually (grid_size hk (g+3))]
    with i hi hg
  exact hi _ le_rfl hg

end Q484.Quant

