import Q484.MovingCompare.CostProfile
import Q484.Quant.PaperPrecision

namespace Q484.Quant
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Filter Q484.Scales Q484.MovingCompare Real

theorem shift_precision_cost {U W P P' t t' : ℝ} {q : ℕ}
    (h : CostProfile U W q P t) (hp : P ≤ P') (ht : t * P = t' * P') :
    CostProfile U W q P' t' := by
  refine ⟨h.hu,h.hq,h.hP.trans hp,h.hA,h.hbig,h.htol,h.hsmall,h.hfinal,?_⟩
  intro n hn
  obtain ⟨hw,hr⟩ := h.control n hn
  constructor
  · intro s b f d g J hs hb hj hg hf hd
    refine (hw s b f d g J hs hb hj hg hf hd).trans_eq ?_
    linarith only [ht]
  intro N V B ε r hN hV hB hε hN' hV' hB' hε' hr'
  refine le_trans ?_ (hr N V B ε r hN hV hB hε hN' hV' hB' hε' hr')
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hN)) le_rfl
  have hh : (2 : ℝ)^(P'/3 + -P') ≤ (2 : ℝ)^(P/3 + -P) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp])
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hh
  rw [mul_left_comm _ ((n:ℝ)*B^(n-1)),mul_left_comm _ ((n:ℝ)*B^(n-1))]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem changed_precision_profile {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a α : ℝ} (hα : 0 < α) (hs : α ≤ a) (C : ℝ) :
    ∀ᶠ i in atTop, CostProfile (auxU k (m i) : ℝ) ((m i : ℝ) * smoothR (m i)^C)
      (upperQ α (m i) (D i)) (precision ((a+α)/2) (m i) (D i)) ((D i : ℝ)^(-a)) := by
  filter_upwards [moving_cost_profile h hk hα C,h.D_top.eventually (eventually_ge_atTop 1)]
    with i hp hi
  have hd : 1 ≤ (D i : ℝ) := by exact_mod_cast hi
  refine shift_precision_cost hp ?_ ?_
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd
      (by linarith : 2*α ≤ 2*((a+α)/2))) (Nat.cast_nonneg _)
  · unfold precision
    rw [mul_left_comm, mul_left_comm _ (m i : ℝ), ← Real.rpow_add (zero_lt_one.trans_le hd),
      ← Real.rpow_add (zero_lt_one.trans_le hd)]
    congr 2
    ring

end Q484.Quant


