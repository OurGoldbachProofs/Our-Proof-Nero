import Q484.Scales.Simultaneous
import Q484.Local.BallPlaces
import Q484.Smooth.GlobalBoxesCard
import Q484.Readout.GridComplete

namespace Q484.ReceivingFull
open Filter Asymptotics Q484.Scales Q484.Local Q484.Division Q484.Smooth Q484.Readout
open scoped Classical

private theorem gridLogPow (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ (m:ℝ)^d → Real.log x ≤ m := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).def
    (show 0 < 1 / ((d:ℝ)+1) by positivity)), eventually_ge_atTop 1] with m hu hm
  intro x hx h
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  change ‖Real.log (m:ℝ)‖ ≤ 1 / ((d:ℝ)+1) * ‖(m:ℝ)^(1:ℝ)‖ at hu
  rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hm'),
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m), div_mul_eq_mul_div, one_mul] at hu
  refine (Real.log_le_log hx h).trans ?_
  rw [Real.log_pow]
  nlinarith [(le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hu, Real.log_nonneg hm']

private theorem gridSmall (A d : ℕ) :
    ∀ᶠ m : ℕ in atTop, (A:ℝ) * ((⌈smoothR m^31⌉₊^2 : ℕ):ℝ)^d ≤ m := by
  filter_upwards [simultaneous_small zero_lt_one A d] with m h
  change ((A * (⌈smoothR m^31⌉₊^2)^d : ℕ):ℝ) < (m:ℝ)^(1:ℝ) at h
  simpa only [Nat.cast_mul, Nat.cast_pow, Real.rpow_one] using h.le

private theorem gridCost (c : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 + (c:ℝ) * ((t+1)^c * ((t+1)^c + 1)) ≤
      (1 + (c:ℝ) * (2^c * (2^c + 1))) * t^(c+c) := by
  have ht₀ : 0 ≤ t := by linarith
  have h : (t+1)^c ≤ (2:ℝ)^c * t^c := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h' : (t+1)^c + 1 ≤ ((2:ℝ)^c+1)*t^c := by
    rw [add_mul, one_mul]
    exact add_le_add h (one_le_pow₀ ht)
  calc
    _ ≤ t^(c+c) + (c:ℝ) * ((2^c*t^c) * ((2^c+1)*t^c)) :=
      add_le_add (one_le_pow₀ ht) (mul_le_mul_of_nonneg_left
        (mul_le_mul h h' (by positivity) (by positivity)) (by positivity))
    _ = _ := by rw [pow_add]; ring

set_option maxHeartbeats 2000000 in
theorem gridScale (k n l c p e₁ : ℕ) (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ B*(m:ℝ)^e₁ →
      let t := ⌈smoothR m^31⌉₊^2
      let J := m * ⌈smoothR m⌉₊^(k+65)
      1 + c * (((t:ℝ)+1)^c * (((t:ℝ)+1)^c + 1)) ≤ (2:ℝ)^(m:ℝ) ∧
      (c:ℝ) * Real.log (t.factorial:ℝ) ≤ m ∧
      Real.log ((c:ℝ)+1) ≤ m ∧ Real.log (((t:ℝ)+1)^c) ≤ m ∧
      Real.log (Fintype.card (JetIndex l J × FullGrid (Fin n) (m^k)):ℝ) ≤ m ∧
      Real.log (p:ℝ) ≤ m ∧ ballThreshold F ≤ m := by
  filter_upwards [gridSmall (1+c*(2^c*(2^c+1))) (c+c), gridSmall c 2,
    gridSmall 1 1, smooth_top.eventually (eventually_ge_atTop 1),
    gridLogPow ((1+(k+65))*l + k*Fintype.card (Q484.Main.Letter (Fin n))),
    gridLogPow ((1+e₁)*2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop B),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.log ((c:ℝ)+1))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.log (p:ℝ)))]
    with m hcost hfac htm hR hcard hball hB hc hp
  intro inst F _ _ hfield t J
  have hr : smoothR m ≤ smoothR m^31 := by
    simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 31)
  have htR : ⌈smoothR m⌉₊ ≤ t :=
    (Nat.ceil_mono hr).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have ht : (1:ℝ) ≤ t := hR.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr htR))
  have htm' : (t:ℝ) ≤ m := by simpa only [Nat.cast_one, one_mul, pow_one] using htm
  have htmn : t ≤ m := by exact_mod_cast htm'
  have ht₀ : 0 < (t:ℝ) := by linarith
  refine ⟨?_,?_,hc,?_,?_,hp,?_⟩
  · refine (gridCost c ht).trans ?_
    apply le_trans (b := (m:ℝ))
    · change ((1+c*(2^c*(2^c+1)) : ℕ):ℝ) * (t:ℝ)^(c+c) ≤ m at hcost
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hcost
    · rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  · have hf : (t.factorial:ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
    have hlog := Real.log_le_log (show 0 < (t.factorial:ℝ) by exact_mod_cast Nat.factorial_pos t) hf
    rw [Real.log_pow] at hlog
    refine le_trans ?_ hfac
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
    rw [sq]
    exact hlog.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos ht₀] : Real.log (t:ℝ) ≤ t) ht₀.le)
  · rw [Real.log_pow]
    refine le_trans ?_ hfac
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < (t:ℝ)+1 by positivity)]
  · apply hcard _ (Nat.cast_nonneg _)
    rw [Fintype.card_prod, Fintype.card_congr (fullGridEquiv (Fin n) (m^k)),
      Fintype.card_fun, Fintype.card_fin]
    have hJ : J ≤ m^(1+(k+65)) := by
      rw [pow_add, pow_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (htR.trans htmn) _)
    have hjet := (jetIndex_card_le_pow l J).trans (Nat.pow_le_pow_left hJ l)
    rw [pow_add, pow_mul, pow_mul (m:ℝ) k]
    exact_mod_cast Nat.mul_le_mul_right ((m^k)^Fintype.card (Q484.Main.Letter (Fin n))) hjet
  · unfold ballThreshold
    have hr₀ := rootDiscr_nonneg F
    have hb := hfield.trans (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (m:ℝ)^e₁))
    apply hball _ (mul_nonneg (Nat.cast_nonneg _) hr₀)
    rw [pow_mul, sq, pow_add, pow_one]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right hr₀) hb)
      (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hb) hr₀ (by positivity)

#print axioms gridScale
end Q484.ReceivingFull
