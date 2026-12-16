import Q484.ExtensionsFull.Dimensions

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Stopping Q484.Scales Real Filter
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

private theorem shapeSlack {U : ℕ} (hu : 40 ≤ U) :
    2 * log (1 + 1/(U:ℝ)^300) ≤ 1/(U:ℝ)^201 * log 2 := by
  have h : (40:ℝ) ≤ U := by exact_mod_cast hu
  have hp : (0:ℝ) < U := by linarith
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hlog
    linarith
  have h₄ : (4:ℝ) ≤ (U:ℝ)^99 := by
    have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ U by linarith) (by decide : 1 ≤ 99)
    rw [pow_one] at hh
    linarith
  have hlog := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/(U:ℝ)^300 by positivity)
  calc
    _ ≤ 2 * (1/(U:ℝ)^300) := by linarith
    _ ≤ 1/(U:ℝ)^201 * (1/2) := by
      rw [show (300:ℕ) = 201 + 99 from rfl, pow_add]
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem shapeForGain {m N s U V r H d : ℕ} [NeZero N]
    (data : Fin d ≃ sliceData H m N s) (hd : 0 < d) (hH : 0 < H)
    (hu : 40 ≤ U) (hv : U ≤ V) (hr : 0 < r) (hs : r*V^1000 ≤ N^m)
    (hf : 2^s*m*2*U^300 ≤ 2^s*(N/2^s))
    (gain : ℝ) (hg : log d + log H + 1 + gain * log 2 ≤ log r) :
    let A := uniformActive (N^m) r V
    let rank := ⌊(A:ℝ)*r*H*((U:ℝ)^500)⁻¹⌋₊
    0 < A ∧ 0 < r ∧ 0 < H ∧
    logb 2 ((A:ℝ)*r*H) ≤ ((m*s:ℕ):ℝ) + logb 2 d + 1/(U:ℝ)^201 ∧
    gain ≤ ((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 H ∧
    (rank:ℝ) / ((A:ℝ)*r*H) ≤ ((U:ℝ)^500)⁻¹ := by
  intro A rank
  have hu₂ : 2 ≤ U := by omega
  have hp : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hN := NeZero.pos N
  obtain ⟨lo,hi⟩ := uniform_shape hr (hu₂.trans hv) hs
  have ha : 0 < A := Nat.pos_of_ne_zero fun e => by
    have h : 0 < A*r := (pow_pos hN m).trans_le lo
    rw [e, zero_mul] at h
    exact lt_irrefl _ h
  have hε : 1/(V:ℝ)^700 ≤ 1/(U:ℝ)^300 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_right₀ hp (by decide : 300 ≤ 700)).trans
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hv) _)
  have hb : (A:ℝ)*r*H ≤ (2:ℝ)^(m*s)*d*(1+1/(U:ℝ)^300)*(1+1/(U:ℝ)^300) := by
    calc
      _ ≤ ((N^m:ℕ):ℝ)*(1+1/(U:ℝ)^300)*H :=
        mul_le_mul_of_nonneg_right
          (hi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) (by positivity))) (by positivity)
      _ = (H:ℝ)*(N:ℝ)^m*(1+1/(U:ℝ)^300) := by rw [Nat.cast_pow]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (sliceRatio hf hu₂ data) (by positivity)
  have hl := log_le_log (by positivity) hb
  conv_rhs at hl =>
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have slack := shapeSlack hu
  refine ⟨ha,hr,hH,?_,?_,?_⟩
  · unfold logb
    rw [div_le_iff₀ h₂, add_mul, add_mul, div_mul_cancel₀ _ h₂.ne']
    linarith
  · rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hl
    have h₂' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hs₁ : 1/(U:ℝ)^201 * log 2 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1/(U:ℝ)^201) h₂').trans
        (div_le_self zero_le_one (one_le_pow₀ hp))
    unfold logb
    apply le_of_mul_le_mul_right _ h₂
    rw [sub_mul, sub_mul, mul_assoc (2:ℝ), div_mul_cancel₀ _ h₂.ne', div_mul_cancel₀ _ h₂.ne']
    linarith
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact Nat.floor_le (by positivity)


theorem shapeOfDimensions {I Core : Type} [Fintype I] [Fintype Core]
    {m N s U : ℕ} [NeZero N] {y : ℝ}
    (dims : PhysicalWordDimensions I Core m N s U y)
    (floor : ∀ n : ℕ, n ≤ U → 2^s*n*2*U^300 ≤ 2^s*(N/2^s)) :
    let H := Fintype.card Core
    let d := Fintype.card (sliceData H m N s)
    let r := ⌈exp (log d + log H + 1 + 7*log 2 + 600*log U)⌉₊
    let V := U*((waveIndices y).card+1)
    let A := uniformActive (N^m) r V
    let rank := ⌊(A:ℝ)*r*H*((U:ℝ)^500)⁻¹⌋₊
    r*V^1000 ≤ N^m →
    40 ≤ U ∧ 0 < m*s ∧ 0 < d ∧ ((m*s:ℕ):ℝ) + logb 2 d ≤ (U:ℝ)/2 ∧
    0 < A ∧ 0 < r ∧ 0 < H ∧
    logb 2 ((A:ℝ)*r*H) ≤ ((m*s:ℕ):ℝ) + logb 2 d + 1/(U:ℝ)^201 ∧
    7 + 600 * logb 2 U ≤ ((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 H ∧
    (rank:ℝ) / ((A:ℝ)*r*H) ≤ ((U:ℝ)^500)⁻¹ := by
  intro H d r V A rank hs
  obtain ⟨ne,hu,hms,hsize,hn,_⟩ := dims
  have hd : 0 < d := Fintype.card_pos_iff.mpr ne
  have he : d = H*(N/2^s)^m := by
    simp only [d, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hH : 0 < H := Nat.pos_of_ne_zero fun e => by
    rw [he,e,zero_mul] at hd
    exact lt_irrefl _ hd
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨hu,hms,hd,?_,?_⟩
  · have hcap : 2^(m*s)*d ≤ 2^(U/2) := by
      calc
        _ = H*(2^s*(N/2^s))^m := by
          rw [he, mul_pow, ← pow_mul, Nat.mul_comm s m]
          ac_rfl
        _ ≤ H*N^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) _)
        _ ≤ _ := hsize
    have hb : (2:ℝ)^(m*s)*d ≤ (2:ℝ)^(U/2) := by exact_mod_cast hcap
    have hl := log_le_log (by positivity) hb
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
    have hhalf : ((U/2:ℕ):ℝ) ≤ (U:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self U 2
    unfold logb
    apply le_of_mul_le_mul_right _ h₂
    rw [add_mul, div_mul_cancel₀ _ h₂.ne']
    exact hl.trans (mul_le_mul_of_nonneg_right hhalf h₂.le)
  · have hr : 0 < r := Nat.ceil_pos.mpr (exp_pos _)
    have hm : m ≤ U := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun e => by
      rw [e,mul_zero] at hms
      exact lt_irrefl _ hms)).trans (Nat.le_of_succ_le hn)
    refine shapeForGain (V := V) (Fintype.equivFin (sliceData H m N s)).symm hd hH hu
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hr hs (floor m hm) _ ?_
    unfold logb
    rw [add_mul, mul_assoc (600:ℝ), div_mul_cancel₀ _ h₂.ne', ← add_assoc]
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr hr)).mpr (Nat.le_ceil _)

end Q484.ExtensionsFull

