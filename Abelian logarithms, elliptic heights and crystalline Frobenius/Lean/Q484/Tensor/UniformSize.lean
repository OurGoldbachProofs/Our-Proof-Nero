import Q484.Tensor.Boxes

namespace Q484.Tensor
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

private theorem uniformDecay {u : ℝ} (hu : 2 ≤ u) (m n : ℕ) (hmn : m + 2 ≤ n) :
    4 * (1 / u^n) ≤ 1 / u^m := by
  have hu0 : 0 < u := by linarith
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ u^2 * u^m := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = u^(2+m) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

private theorem uniformAbsorb {e f : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hf : 4*e ≤ f) :
    (1+e)*(1+e) ≤ 1+f := by nlinarith

private theorem uniformSizeCore (S A I R U : ℕ) (hr : 0 < R) (hu : 2 ≤ U)
    (hi : R*U^1000 ≤ I) (hs : R*U^1000 ≤ S)
    (hv : (A : ℝ)*I ≤ S*(1+1/(U : ℝ)^1000))
    (f g : ℝ) (hf : 0 ≤ f) (hef : 4*(1/(U : ℝ)^1000) ≤ f) (hfg : 4*f ≤ g) :
    A*((I+R-1)/R) ≤ ⌈(S : ℝ)/R*(1+f)⌉₊ ∧
      (⌈(S : ℝ)/R*(1+f)⌉₊ : ℝ)*R ≤ S*(1+g) := by
  let a := ⌈(S : ℝ)/R*(1+f)⌉₊
  have hu' : (2 : ℝ) ≤ U := by exact_mod_cast hu
  have hu0 : 0 < (U : ℝ) := by linarith
  have hr' : 0 < (R : ℝ) := by exact_mod_cast hr
  let e := 1/(U : ℝ)^1000
  have he : 0 ≤ e := by unfold e; positivity
  have he1 : e ≤ 1 := by
    unfold e
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by linarith)
  change 4*e ≤ f at hef
  have hpad (n : ℕ) (h : R*U^1000 ≤ n) : (R : ℝ) ≤ n*e := by
    unfold e
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  have hceil : (a : ℝ) ≤ (S : ℝ)/R*(1+f) + 1 := by
    change (⌈(S : ℝ)/R*(1+f)⌉₊ : ℝ) ≤ _
    exact (Nat.ceil_lt_add_one (mul_nonneg
      (div_nonneg (Nat.cast_nonneg S) hr'.le) (add_nonneg zero_le_one hf))).le
  constructor
  · have hblock : (((I+R-1)/R : ℕ) : ℝ) * R ≤ (I : ℝ)*(1+e) := by
      rw [mul_add, mul_one]
      have h := (padded_box_bounds I R hr).2.le
      rw [mul_comm R] at h
      exact le_trans (by exact_mod_cast h : (((I+R-1)/R : ℕ) : ℝ) * R ≤ (I : ℝ)+R)
        (add_le_add le_rfl (hpad I hi))
    have hreal : (A : ℝ) * (((I+R-1)/R : ℕ) : ℝ) ≤ (S : ℝ)/R*(1+f) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr', mul_assoc]
      calc
        _ ≤ (A : ℝ) * (I * (1+e)) := mul_le_mul_of_nonneg_left hblock (by positivity)
        _ = (A : ℝ)*I*(1+e) := (mul_assoc _ _ _).symm
        _ ≤ (S : ℝ)*(1+e)*(1+e) := mul_le_mul_of_nonneg_right hv (by positivity)
        _ ≤ (S : ℝ)*(1+f) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (uniformAbsorb he he1 hef) (by positivity)
    have hb : (A : ℝ) * (((I+R-1)/R : ℕ) : ℝ) ≤ (a : ℝ) :=
      hreal.trans (Nat.le_ceil _)
    exact_mod_cast hb
  · calc
      _ ≤ ((S : ℝ)/R*(1+f)+1)*R := mul_le_mul_of_nonneg_right hceil hr'.le
      _ = (S : ℝ)*(1+f)+R := by
        rw [add_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hr'.ne']
      _ ≤ (S : ℝ)*(1+f)+S*e := add_le_add le_rfl (hpad S hs)
      _ = (S : ℝ)*(1+f+e) := (mul_add _ _ _).symm
      _ ≤ (S : ℝ)*(1+g) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem uniformSize (S A I R U : ℕ) (hr : 0 < R) (hu : 2 ≤ U)
    (hi : R*U^1000 ≤ I) (hs : R*U^1000 ≤ S)
    (hv : (A : ℝ)*I ≤ S*(1+1/(U : ℝ)^1000)) :
    let a := ⌈(S : ℝ)/R*(1+1/(U : ℝ)^800)⌉₊
    A*((I+R-1)/R) ≤ a ∧ (a : ℝ)*R ≤ S*(1+1/(U : ℝ)^700) := by
  have hu' : (2 : ℝ) ≤ U := by exact_mod_cast hu
  exact uniformSizeCore S A I R U hr hu hi hs hv _ _ (by positivity)
    (uniformDecay hu' 800 1000 (by decide)) (uniformDecay hu' 700 800 (by decide))

end Q484.Tensor
