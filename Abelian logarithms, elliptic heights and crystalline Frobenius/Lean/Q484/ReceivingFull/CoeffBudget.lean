import Q484.ReceivingFull.LiftCost

namespace Q484.ReceivingFull
open Real

private theorem coeff_from_log {x b : ℝ} (h : log x ≤ b) : x ≤ exp b := by
  by_cases hx : 0 < x
  · exact (exp_log hx).symm.le.trans (exp_le_exp.mpr h)
  exact (le_of_not_gt hx).trans (exp_pos _).le

private theorem coeff_add {x y a b : ℝ} (hx : x ≤ exp a) (hy : y ≤ exp a)
    (hb : a + 1 ≤ b) : x + y ≤ exp b := by
  refine (add_le_add hx hy).trans (le_trans ?_ (exp_le_exp.mpr hb))
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (1 : ℝ)]) (exp_pos _).le

private theorem coeff_mul {x y a b : ℝ} (hx : x ≤ exp a) (hy : y ≤ exp b)
    (hy0 : 0 ≤ y) : x * y ≤ exp (a + b) := by
  rw [exp_add]
  exact mul_le_mul hx hy hy0 (exp_pos _).le

private theorem coeff_small_mul {x b : ℝ} (hx : x ≤ b) (hb : 0 ≤ b) :
    x * log 2 ≤ b := by
  have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_right hx (log_pos (by norm_num : (1 : ℝ) < 2)).le).trans
    (mul_le_of_le_one_right hb ht)

private theorem coeff_sum {x Y c z b budget : ℝ} (hb : 1 ≤ b) (hB : 172*b ≤ budget)
    (hx0 : 0 ≤ x) (hY0 : 0 ≤ Y) (hx : x ≤ exp b) (hy : Y ≤ exp b)
    (hc : c ≤ exp b) (hz : z ≤ exp (171*b)) :
    (x + c * (Y * (x * Y + 1))) + z ≤ exp budget := by
  have h₁ : x * Y + 1 ≤ exp (3*b) :=
    coeff_add (coeff_mul hx hy hY0) (one_le_exp (by linarith : 0 ≤ b+b)) (by linarith)
  have h₂ := coeff_mul hc (coeff_mul hy h₁ (by positivity)) (by positivity)
  have h₃ : x + c * (Y * (x * Y + 1)) ≤ exp (171*b) :=
    coeff_add (hx.trans (exp_le_exp.mpr (by linarith : b ≤ b+(b+3*b)))) h₂ (by linarith)
  exact coeff_add h₃ hz (by linarith)

set_option maxHeartbeats 800000 in
/-- The receiving correction has one common height bound and one
archimedean coefficient bound. The letter count t and matrix size card
are independent, and the constants allow the precision 2P. -/
theorem coeff_budget (p : ℕ) [Fact p.Prime] (bits t c card : ℕ)
    (hTotal cost aMax L P disc budget : ℝ) (hL0 : 0 ≤ L) (hP0 : 0 ≤ P)
    (hB : 1000 ≤ budget)
    (hbits : (bits : ℝ) ≤ budget / 1000) (htotal : hTotal ≤ budget / 1000)
    (hfac : (c : ℝ) * log (t.factorial : ℝ) ≤ budget / 1000)
    (hcost : cost ≤ budget / 1000) (ha : aMax ≤ budget / 1000)
    (hc : log ((c : ℝ) + 1) ≤ budget / 1000)
    (hy : log (((t : ℝ) + 1)^c) ≤ budget / 1000)
    (hcard : log (card : ℝ) ≤ budget / 1000)
    (hL : L ≤ budget / 1000) (hP : P ≤ budget / 1000)
    (hp : log (p : ℝ) ≤ budget / 1000) (hdisc : disc ≤ budget / 1000) :
    let e := ⌈L / (log p / log 2)⌉₊
    let m := 2*e + ⌈40*(2*P) / (log p / log 2)⌉₊ + 1
    let C₀ := (exp disc * (p : ℝ)^m / (p : ℝ)^e)^2
    let heightBound := ((bits + hTotal + log ((t.factorial : ℝ)^c) / log 2 + cost) * log 2 +
        (2*(e : ℝ)*log p + log (max 1 ((card : ℝ)*C₀))) + log 2)
    let Y := ((t : ℝ)+1)^c
    let maxCoeff := ((2 : ℝ)^aMax + c * (Y * ((2 : ℝ)^aMax * Y + 1))) + card * C₀
    heightBound ≤ budget ∧ maxCoeff ≤ exp budget := by
  intro e m C₀ heightBound Y maxCoeff
  have hb : 0 ≤ budget / 1000 := by linarith only [hB]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨he,hm⟩ := lift_log p L P disc hL0 hP0
  change 2 * (e : ℝ) * log p ≤ 2 * (L * log 2 + log p) at he
  have hC : C₀ ≤ exp (170 * (budget / 1000)) := by
    refine hm.trans (exp_le_exp.mpr ?_)
    rw [add_mul L, mul_assoc (80 : ℝ) P]
    linarith only [coeff_small_mul hL hb, coeff_small_mul hP hb, hp, hdisc]
  have hZ : (card : ℝ) * C₀ ≤ exp (171 * (budget / 1000)) := by
    have h0 : 0 ≤ C₀ := sq_nonneg _
    exact (coeff_mul (coeff_from_log hcard) hC h0).trans (exp_le_exp.mpr (le_of_eq (by ring)))
  constructor
  · have hmax : log (max 1 ((card : ℝ)*C₀)) ≤ 171 * (budget / 1000) := by
      have hm' := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 ((card : ℝ)*C₀)))
        (max_le (one_le_exp (by positivity : 0 ≤ 171 * (budget / 1000))) hZ)
      rwa [log_exp] at hm'
    have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold heightBound
    rw [log_pow, add_mul, add_mul, add_mul, div_mul_cancel₀ _ h₂.ne']
    linarith only [he, coeff_small_mul hL hb, hp, hmax, hl2, hB, coeff_small_mul hbits hb,
      coeff_small_mul htotal hb, hfac, coeff_small_mul hcost hb]
  · have hx : (2 : ℝ)^aMax ≤ exp (budget / 1000) := by
      rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact exp_le_exp.mpr (coeff_small_mul ha hb)
    exact coeff_sum (x := (2 : ℝ)^aMax) (Y := Y) (c := (c : ℝ)) (z := (card : ℝ)*C₀)
      (b := budget / 1000) (budget := budget) (by linarith only [hB]) (by linarith only [hB])
      (by positivity) (by unfold Y; positivity) hx (coeff_from_log hy)
      ((le_add_of_nonneg_right zero_le_one).trans (coeff_from_log hc)) hZ

end Q484.ReceivingFull


