import Q484.TraceNext.OrdinaryLoss
import Q484.TraceFull.FloorScale

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics
set_option maxHeartbeats 1800000

variable {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
include hm hd hr hl

/-- The floor is used only to dominate a real precision from above. -/
theorem realLossSquare {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ i in atTop, (M i:ℝ) * D i^(2*a) * smoothR (M i)^c ≤ (M i:ℝ)^2 := by
  have h := floor_scale hm hd hr hl
  filter_upwards [h.precision_square (2*a) c, floor_compare hd,
    hd.eventually (eventually_ge_atTop 4)] with i hs hf h4
  have hf2 : 2 ≤ (⌊D i⌋₊:ℝ) := by linarith only [h4,hf.2.2]
  have hd2 : D i ≤ (⌊D i⌋₊:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two]
    nlinarith only [hf2,hf.2.2]
  have hu := Real.rpow_le_rpow (by linarith : 0 ≤ D i) hd2 (by positivity : 0 ≤ 2*a)
  rw [← Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) ⌊D i⌋₊)] at hu
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (M i)))
    (Real.rpow_pos_of_pos (smoothR_pos (M i)) c).le).trans hs

private theorem realLossData {a : ℝ} (ha : 0 < a) (e : ℕ) (C : ℝ) :
    ∀ᶠ j in atTop,
      let m := (M j : ℝ)
      4 ≤ m ∧ 4 ≤ m * D j^(2*a) ∧ 2 ≤ smoothR (M j) ∧ C*m^e ≤ (2:ℝ)^(m^2) := by
  filter_upwards [hm.eventually (eventually_ge_atTop 4),
    hd.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop C),
    hm.eventually (eventually_ge_atTop (e+1))] with j hm₀ hd₀ hr₀ hC he
  intro m
  have hm' : 4 ≤ m := by unfold m; exact_mod_cast hm₀
  refine ⟨hm',hm'.trans (le_mul_of_one_le_right (by linarith : 0 ≤ m)
    (Real.one_le_rpow hd₀ (by positivity : 0 ≤ 2*a))),hr₀,?_⟩
  have hb : m ≤ (2 : ℝ)^m := by
    unfold m
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := M j)).le
  calc
    _ ≤ m * m^e := mul_le_mul_of_nonneg_right (show C ≤ m from hC)
      (pow_nonneg (by linarith) _)
    _ = m^(e+1) := (pow_succ' m e).symm
    _ ≤ ((2 : ℝ)^m)^(e+1) := pow_le_pow_left₀ (by linarith) hb _
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), sq m]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_left (by unfold m; exact_mod_cast he) (by linarith)

theorem realOrdinaryLoss (k : ℕ)
    (a E : ℝ) (ha : 0 < a) (e : ℕ) (C : ℝ) :
    ∀ᶠ j in atTop,
      let m := (M j : ℝ)
      let R := smoothR (M j)
      let P := m * D j^(2*a)
      ∀ (x y z loss : ℝ), loss ≤ m * R^E →
        x ≤ (2 : ℝ)^(-2*P) → y ≤ C * m^e * (2 : ℝ)^(-2*m^3) →
        z ≤ (2 : ℝ)^(-P*R) →
        (x + y + z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-P) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [realLossData hm hd hr hl ha e C, realLossSquare hm hd hr hl ha 0,
    h.absorb k 2 0 E (by positivity : 0 < 2*a), floor_compare hd] with j dat hs hR hf
  intro m R P x y z loss hcost hx hy hz
  obtain ⟨hm4,hp4,hr2,hc⟩ := dat
  simp only [Real.rpow_zero, mul_one] at hs hR
  refine ordinaryLossExplicit hm4 hp4 hs hc hr2 ?_ hx hy hz
  have hle : 2 * R^E ≤ D j^(2*a) := hR.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hf.2.1 (by positivity))
  change loss ≤ m * D j^(2*a) / 2
  linarith only [hcost,mul_le_mul_of_nonneg_left hle (show 0 ≤ m from Nat.cast_nonneg _)]

theorem realStrongLoss
    {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (target : ℝ) (e : ℕ) (C : ℝ) :
    ∀ᶠ j in atTop,
      let m := (M j : ℝ)
      let R := smoothR (M j)
      let P := m * D j^(2*a)
      let T := max E target + 2
      ∀ (x y z loss : ℝ), loss ≤ P * R^E →
        x ≤ (2 : ℝ)^(-(P*R^(T+1))) → y ≤ C * m^e * (2 : ℝ)^(-2*m^3) →
        z ≤ (2 : ℝ)^(-(P*R^(T+1))) →
        (x + y + z) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-(P*R^target)) := by
  filter_upwards [realLossData hm hd hr hl ha e C,
    realLossSquare hm hd hr hl ha (max E target + 1)] with j dat hs
  intro m R P T x y z loss hcost hx hy hz
  obtain ⟨hm4,hp4,hr2,hc⟩ := dat
  change 4 ≤ P at hp4
  change 2 ≤ R at hr2
  have hp : 0 ≤ P := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  let A := max E target
  have hA : 0 ≤ A := hE.trans (le_max_left _ _)
  have hh : 4 ≤ P*R^(A+1) := hp4.trans (le_mul_of_one_le_right hp
    (Real.one_le_rpow hr1 (by positivity)))
  have he : P*R^E ≤ P*R^A := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)) hp
  have hcost' : loss ≤ P*R^(A+1)/2 := by
    rw [Real.rpow_add hr0 A 1,Real.rpow_one,← mul_assoc]
    linarith only [hcost,he,mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ P*R^A)]
  have hbig : P*R^(A+1)*R ≤ P*R^(T+1) := by
    rw [mul_assoc,← Real.rpow_add_one hr0.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
      (by unfold T A; linarith)) hp
  have hx' : x ≤ (2:ℝ)^(-2*(P*R^(A+1))) := hx.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      linarith only [hbig, mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ P*R^(A+1))]))
  have hz' : z ≤ (2:ℝ)^(-(P*R^(A+1))*R) := hz.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbig]))
  refine (ordinaryLossExplicit hm4 hh hs hc hr2 hcost' hx' hy hz').trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
      (by unfold A; linarith [le_max_right E target])) hp))

end Q484.TraceNext
