import Q484.Quant.LocalStationRead
import Q484.Tensor.SliceReal
import Q484.Scales.Paper

namespace Q484.Quant
open Q484.Scales Q484.Smooth Q484.Tensor Q484.Criterion Filter
open scoped Classical

set_option maxHeartbeats 1300000 in
theorem station_arch_finite {n U M T bits r d w : ℕ} {B : ℝ}
    (hn : n + 1 ≤ U) (hd : d ≤ 2^(U/2)) (hr : r ≤ 2^U)
    (hbits : 2*U+2*M+T+1+2 ≤ bits) (hB : 0 ≤ B) (hw : (w : ℝ)*B ≤ 2^T) :
    (d : ℝ)^(n+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
      ((w : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
        (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^n ≤
      ((2 : ℝ)^bits)^(8*U) := by
  let W := (2 : ℝ)^bits
  have hW : 4 ≤ W := by
    change (4 : ℝ) ≤ 2^bits
    exact (show (4 : ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : 1 ≤ W := by linarith
  have h0 : 0 ≤ W := by linarith
  have he : 2 / (2 : ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) h1
  have hz : 1 + 2 / (2 : ℝ)^bits ≤ W := by linarith
  have add (j : ℕ) (hj : j + 2 ≤ bits) : (2 : ℝ)^j + 2 / (2 : ℝ)^bits ≤ W := by
    have hj' : (2 : ℝ)^(j+2) ≤ W := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_add] at hj'
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  have hd' : (d : ℝ) ≤ W := by
    exact (show (d : ℝ) ≤ 2^(U/2) by exact_mod_cast hd).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr' : (r : ℝ) ≤ W :=
    (show (r : ℝ) ≤ 2^U by exact_mod_cast hr).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hw' : (w : ℝ)*B ≤ W := hw.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hop : (w : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
        (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits) ≤ W^4 := by
    rw [mul_left_comm (w : ℝ)]
    refine (add_le_add (mul_le_mul hz hw' (by positivity) h0)
      (mul_le_mul (mul_le_mul hr' hz (by positivity) h0) (add _ hbits)
        (by positivity) (by positivity))).trans ?_
    have h₂ := pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)
    nlinarith only [h₂, mul_le_mul_of_nonneg_left hW (pow_nonneg h0 3)]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hd' (n+1))
    (pow_le_pow_left₀ (by positivity) (add M (by omega)) 2) (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) hop n) (by positivity) (by positivity)).trans ?_
  rw [← pow_add, ← pow_mul W 4 n, ← pow_add]
  exact pow_le_pow_right₀ h1 (by omega)

theorem station_arch_exponent {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop, ∀ bits : ℕ, (bits : ℝ) ≤ (m i : ℝ) * smoothR (m i)^c →
      ((2 : ℝ)^bits)^(8*auxU k (m i)) ≤
        (2 : ℝ)^((m i : ℝ) * smoothR (m i)^(max c 0+2)) := by
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8),
    (h.U_R k 1 (show (0 : ℝ) < 1 by norm_num)).def (show (0 : ℝ) < 1 by norm_num)]
    with i hr hu
  intro bits hb
  change 8 ≤ smoothR (m i) at hr
  have hr0 := smoothR_pos (m i)
  have hr1 : 1 ≤ smoothR (m i) := by linarith
  rw [Real.rpow_one, Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hr0] at hu
  rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_add hr0, Real.rpow_two, sq,
    ← mul_assoc (m i : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  exact mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)) (Nat.cast_nonneg _)))
    (mul_le_mul hr hu (by positivity) hr0.le) (by positivity) (by positivity)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem station_actual_arch_scale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      ∀ {F State : Type} [Field F] [NumberField F] [Fintype State] [DecidableEq State]
        {H rows N s M T bits r w : ℕ} {B : ℝ}
        (ops : Fin (rows*s) × Bool → Matrix State State F)
        (out : Matrix (sliceEndpoint H rows N s) State F)
        (input : Matrix State (sliceEndpoint H rows N s) F)
        (σ₀ : F →ₐ[ℚ] ℂ),
        rows*s + 1 ≤ U → Fintype.card State ≤ 2^(U/2) → r ≤ 2^U →
        2*U+2*M+T+1+2 ≤ bits → 0 ≤ B → (w : ℝ)*B ≤ 2^T →
        (bits : ℝ) ≤ (m i : ℝ) * smoothR (m i)^c →
        (Real.sqrt (∑ a, ‖σ₀ (sliceK ops word out input a) - exactTest N s rows H a‖^2) ≤
          (2 : ℝ)^(-((U : ℝ)^400))) →
        (∀ (τ : F →+* ℂ) a, ‖τ (sliceK ops word out input a)‖ ≤
          (Fintype.card State : ℝ)^(rows*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
          ((w : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
            (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(rows*s)) →
        let endpoint := sliceMatrix ops word out input
        (∀ u v, ‖stationIdentity u v - σ₀ (stationMatrix endpoint u v)‖ ≤
          (2 : ℝ)^(-((U : ℝ)^400))) ∧
        (∀ (σ : F →ₐ[ℚ] ℂ) p j, ‖σ (endpoint p j)‖ ≤
          (2 : ℝ)^((m i : ℝ) * smoothR (m i)^(max c 0+2))) := by
  filter_upwards [station_arch_exponent h k c] with i hex
  intro U F State _ _ _ _ H rows N s M T bits r w B ops out input σ₀ hn hd hr hbits
    hB hw hb he hall endpoint
  have hs := (station_arch_finite hn hd hr hbits hB hw).trans (hex bits hb)
  have hsize (τ : F →+* ℂ) (p j) : ‖τ (endpoint p j)‖ ≤
      (2 : ℝ)^((m i : ℝ) * smoothR (m i)^(max c 0+2)) := by
    unfold endpoint
    rw [sliceMatrix_sliceK]
    exact (hall τ _).trans hs
  exact ⟨(sliceStation_bounds ops out input σ₀.toRingHom hsize he).2,
    fun σ => hsize σ.toRingHom⟩

end Q484.Quant
