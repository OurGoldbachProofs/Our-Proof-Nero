import Q484.Scales.UpperEnvelope
import Q484.Scales.WordScale

namespace Q484.Main
open Filter Q484.Scales

set_option maxHeartbeats 1300000 in
theorem word_gain_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a α c C : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hle : α ≤ 2*a) (hc : 0 ≤ c) (hC : c < C) (p : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let U := auxU k (m i)
      let t := U^100
      let P := precision a (m i) (D i)
      let x := (m i:ℝ) * R^c
      let y := P*R^c
      let q := upperQ α (m i) (D i)
      2 ≤ x ∧ x ≤ y ∧
      ∀ (n : ℕ), n+1 ≤ U → ∀ w : ℝ, (D i:ℝ)^(α-2*a) ≤ w →
        3*x*(n+1:ℝ) ≤ P*R^C ∧
        2*(q:ℝ) + 4*x*(n+1:ℝ)*(t+1:ℝ) ≤ w*(P-Real.logb 2 p) ∧
        (q:ℝ) + 6*y*(n+1:ℝ)*(t+1:ℝ) ≤ P*R^C := by
  filter_upwards [h.D_top.eventually (eventually_ge_atTop 1),
    h.m_top.eventually (eventually_ge_atTop 2),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop (2*Real.logb 2 p)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.threshold (show 0 < α/2 by positivity) 12,
    h.absorb k 8 (↑(101:ℕ)) c (show 0 < α/2 by positivity),
    h.word_scale k 1 (a := a) (C := c) (E := c) (β := C+1) (η := C)
      ha hc le_rfl (by linarith) hC (by linarith)] with i hD hm hmp hR h12 hab hscale
  intro R U t P x y q
  have hd : (1:ℝ) ≤ D i := by exact_mod_cast hD
  have hd₀ : 0 < (D i:ℝ) := by linarith
  have hr : 1 ≤ R := hR
  have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hp : (m i:ℝ) ≤ P := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hd (by positivity : 0 ≤ 2*a))
  have hp₀ : 0 ≤ P := by linarith
  have hxr : 1 ≤ R^c := Real.one_le_rpow hr hc
  have hx : 2 ≤ x := hm'.trans (le_mul_of_one_le_right (by positivity) hxr)
  have hxy : x ≤ y := mul_le_mul_of_nonneg_right hp (by linarith)
  refine ⟨hx,hxy,?_⟩
  intro n hn w hw
  have hnu : (n:ℝ)+1 ≤ U := by exact_mod_cast hn
  have hu : 1 ≤ (U:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht : 1 ≤ (t:ℝ) := by unfold t; rw [Nat.cast_pow]; exact one_le_pow₀ hu
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := by linarith
  obtain ⟨hq₁,hq₂⟩ := upperQ_bounds (m := m i) (D := D i) (a := α) (by omega) hD h12
  have hq : 4*x*(n+1:ℝ)*(t+1:ℝ) ≤ q := by
    calc
      _ ≤ 4*x*(U:ℝ)*(2*(t:ℝ)) := by gcongr; linarith
      _ = (m i:ℝ)*(8*(U:ℝ)^101*R^c) := by
        unfold x t
        rw [Nat.cast_pow,show (101:ℕ) = 100+1 by decide,pow_succ]
        ring
      _ ≤ (m i:ℝ)*(D i:ℝ)^(α/2) := by
        rw [Real.rpow_natCast] at hab
        exact mul_le_mul_of_nonneg_left hab (by positivity)
      _ ≤ _ := hq₁
  have hqP : 6*(q:ℝ) ≤ P := hq₂.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd hle) (by positivity))
  have hgain : 6*(q:ℝ) ≤ w*P := by
    apply hq₂.trans
    calc
      _ = (D i:ℝ)^(α-2*a)*P := by
        unfold P precision
        rw [mul_left_comm, ← Real.rpow_add hd₀, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw hp₀
  have hw₀ : 0 ≤ w := (Real.rpow_nonneg hd₀.le _).trans hw
  have hw' := mul_le_mul_of_nonneg_left (show 2*Real.logb 2 p ≤ P from hmp.trans hp) hw₀
  have hy : 40*y*(n+1:ℝ)*(t+1:ℝ) ≤ P*R^C := by
    have hs := hscale.2.2.2.2.2.2.2
    rw [add_sub_cancel_right, Nat.cast_add, Nat.cast_one] at hs
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnu
      (show 0 ≤ 40*y by positivity)) (show 0 ≤ (t:ℝ)+1 by positivity)).trans hs
  have h₁ := le_mul_of_one_le_right (show 0 ≤ y*((n:ℝ)+1) by positivity)
    (show 1 ≤ (t:ℝ)+1 by linarith)
  have h₂ := le_mul_of_one_le_right hy₀ (show 1 ≤ (n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h₃ : P ≤ y := le_mul_of_one_le_right hp₀ hxr
  refine ⟨?_,?_,?_⟩
  · linarith only [hy,h₁,mul_le_mul_of_nonneg_right hxy (show 0 ≤ (n:ℝ)+1 by positivity),h₂,hy₀]
  · linarith only [hq,hgain,hw']
  · linarith only [hqP,h₁,h₂,h₃,hy,hy₀]

end Q484.Main
