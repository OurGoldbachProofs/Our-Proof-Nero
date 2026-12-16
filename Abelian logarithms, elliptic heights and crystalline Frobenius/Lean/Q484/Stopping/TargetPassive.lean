import Q484.Stopping.SelectedRank
import Q484.Stopping.TargetSimplexLoss
import Q484.Stopping.TargetPassiveCard
import Q484.Stopping.TargetPassiveScale

namespace Q484.Stopping
open Q484.Smooth Q484.Scales Filter

set_option maxHeartbeats 2200000 in
theorem target_passive {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (d : ℕ) {B : ℝ} (hb : 1 ≤ B) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let n := Fintype.card (Fin k × Fin ⌈(X (m i))^3⌉₊)
    let J := m i * ⌈R⌉₊^(k+65)
    let N := m i ^ k
    let H := R ^ 2
    1+(d:ℝ)*(B*(N+(N:ℝ)*J)) ≤ Real.exp H ∧
    ∀ f : ℕ, f ≤ (J^d*N^d)^n →
    (f:ℝ) * (Real.exp ((J:ℝ)*H)^n * simplexLoss d J B ^ n) ≤
      (2:ℝ)^((m i:ℝ)*R^(k+70)) := by
  filter_upwards [target_passive_scale scale k d B, target_rows_real scale hk,
    scale.m_top.eventually (eventually_ge_atTop (max 1 d)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 1 (10/Real.log 2))),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((2:ℝ)^(k+65)))]
    with i hs hn hm hr hbig
  intro R n J N H
  obtain ⟨hj,hb',he,hN⟩ := hs
  refine ⟨he,?_⟩
  intro f hf
  have hR : 1 ≤ R := (le_max_left _ _).trans hr
  have hlog : 10 ≤ R * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp ((le_max_right _ _).trans hr)
  have hm' : 1 ≤ (m i:ℝ) := by exact_mod_cast (le_max_left _ _).trans hm
  have hd : (d:ℝ) ≤ m i := by exact_mod_cast (le_max_right _ _).trans hm
  have hH : 0 ≤ H := sq_nonneg _
  have hn' : (n:ℝ) ≤ R := hn
  have hj' : (J:ℝ)+d+1+J ≤ Real.exp H := hj
  have hJ : (J:ℝ) ≤ Real.exp H := by linarith
  have hp : 1 ≤ (m i:ℝ)*R^(k+66) := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hR)
  have hJ' : (J:ℝ) ≤ 2*((m i:ℝ)*R^(k+66)) := by
    have ht : (J:ℝ) ≤ (m i:ℝ)*R^(k+66) := by
      unfold J
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh : (⌈R⌉₊:ℝ) ≤ 2*R := by
        have := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
        linarith
      calc
        _ ≤ (2*R)^(k+65) := pow_le_pow_left₀ (by positivity) hh _
        _ = 2^(k+65)*R^(k+65) := mul_pow _ _ _
        _ ≤ R*R^(k+65) := mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = R^(k+66) := by exact (pow_succ' R (k+65)).symm
    linarith
  have hc := (Nat.cast_le (α:=ℝ) |>.mpr hf).trans
    (target_passive_card (d:=d) (n:=n) hH hJ hN)
  have hs' := target_simplex_loss hb hH hj' hb'
  have hpos : 0 ≤ simplexLoss d J B := by unfold simplexLoss; positivity
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hs' n)
    (by positivity : 0 ≤ Real.exp ((J:ℝ)*H)^n)) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have hd' : (d:ℝ) ≤ (m i:ℝ)*R^(k+66) := hd.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  calc
    _ = (2*(d:ℝ)+4*J)*n*H := by ring
    _ ≤ (10*((m i:ℝ)*R^(k+66)))*R*H := by
      apply mul_le_mul_of_nonneg_right _ hH
      exact mul_le_mul (by linarith) hn' (by positivity) (by positivity)
    _ = 10*((m i:ℝ)*R^(k+69)) := by unfold H; rw [pow_add R k 66,pow_add R k 69]; ring
    _ ≤ (R*Real.log 2)*((m i:ℝ)*R^(k+69)) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by rw [pow_add R k 69,pow_add R k 70]; ring

end Q484.Stopping



