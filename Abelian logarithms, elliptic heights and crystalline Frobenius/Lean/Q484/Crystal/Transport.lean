import Mathlib

namespace Q484.Crystal

open Filter Topology

section
variable {A : Type*} [Monoid A]

/-- Section 7, with F n evaluated at the n-th Frobenius iterate. -/
def frobeniusProduct (F : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => F n * frobeniusProduct F n

theorem frobeniusProduct_transport (F P : ℕ → A) (U : A)
    (horizontal : ∀ n, F n * P n = P (n+1) * U) (n : ℕ) :
    frobeniusProduct F n * P 0 = P n * U ^ n := by
  induction n with
  | zero => simp [frobeniusProduct]
  | succ n ih =>
    rw [frobeniusProduct, mul_assoc, ih, ← mul_assoc, horizontal,
      mul_assoc, pow_succ']

def normalizedPullback (U : Aˣ) (R : ℕ → A) (n : ℕ) : A :=
  (↑(U⁻¹) : A) ^ n * R n

theorem normalizedPullback_stable (U : Aˣ) (R : ℕ → A) (N : ℕ)
    (step : ∀ n ≥ N, R (n+1) = ↑U * R n) (n : ℕ) (hn : N ≤ n) :
    normalizedPullback U R n = normalizedPullback U R N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    unfold normalizedPullback
    rw [step n hn, pow_succ, mul_assoc, ← mul_assoc (↑(U⁻¹) : A)]
    simp
end

section
variable {A : Type*} [NormedRing A]

private theorem transport_error_zero (D E : ℕ → A) (q : ℝ) (s : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, ‖D n‖ ≤ q ^ n)
    (he : ∀ᶠ n in atTop, ‖E n‖ ≤ s n)
    (hs : Tendsto (fun n : ℕ => q ^ n * s n) atTop (𝓝 0)) :
    Tendsto (fun n => D n * E n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hs
  filter_upwards [hd, he] with n h₁ h₂
  exact (norm_mul_le _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

/-- The two local bounds concern the unnormalized congruence and the
horizontal solution separately. No convergence of a matrix inverse is needed. -/
theorem normalizedPullback_identification (F P R : ℕ → A) (U V : Aˣ)
    (N : ℕ) (step : ∀ n ≥ N, R (n+1) = ↑U * R n)
    (horizontal : ∀ n, F n * P n = P (n+1) * ↑U)
    (initial : P 0 = ↑V) (q : ℝ) (s : ℕ → ℝ)
    (hinv : ∀ᶠ n : ℕ in atTop, ‖(↑(U⁻¹) : A) ^ n‖ ≤ q ^ n)
    (hpow : ∀ᶠ n : ℕ in atTop, ‖(↑U : A) ^ n‖ ≤ 1)
    (hcong : ∀ᶠ n in atTop, ‖R n - frobeniusProduct F n‖ ≤ s n)
    (hsol : ∀ᶠ n in atTop, ‖P n - 1‖ ≤ s n)
    (hs : Tendsto (fun n : ℕ => q ^ n * s n) atTop (𝓝 0)) :
    normalizedPullback U R N = ↑(V⁻¹) := by
  have h₁ := transport_error_zero (fun n : ℕ => (↑(U⁻¹) : A) ^ n)
    (fun n => R n - frobeniusProduct F n) q s hinv hcong hs
  have h₂ := transport_error_zero (fun n : ℕ => (↑(U⁻¹) : A) ^ n)
    (fun n => (P n - 1) * (↑U : A) ^ n) q s hinv (by
      filter_upwards [hsol, hpow] with n hp hu
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hp)) hs
  have h := (h₁.mul_const (↑V : A)).add h₂
  rw [zero_mul, zero_add] at h
  have hc : Tendsto (fun _ : ℕ => normalizedPullback U R N * ↑V - 1)
      atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← normalizedPullback_stable U R N step n hn]
    unfold normalizedPullback
    have ht := frobeniusProduct_transport F P (↑U : A) horizontal n
    rw [initial] at ht
    have hu : (↑(U⁻¹) : A) ^ n * (↑U : A) ^ n = 1 := by
      clear ht hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ' (↑U : A), mul_assoc,
          ← mul_assoc (↑(U⁻¹) : A)]
        simpa using ih
    simp only [mul_assoc, sub_mul, one_mul, mul_sub, ht, hu]
    abel
  have he : normalizedPullback U R N * ↑V = 1 :=
    sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)
  calc
    _ = normalizedPullback U R N * ↑V * ↑(V⁻¹) := by simp [mul_assoc]
    _ = _ := by rw [he, one_mul]
end

/-- Exponential decay of both normalized errors over the ramified base. -/
theorem transport_floor_decay (p q b C : ℝ) (hp : 1 < p) (hq : 1 < q)
    (hb : 0 < b) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => q ^ n * (C / p ^ ⌊b * q ^ n⌋₊)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt q hp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hlim : Tendsto (fun n : ℕ => (m : ℝ) * (n / q ^ n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hq).const_mul (m : ℝ)
  have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ q / p ^ m by positivity)
    ((div_lt_one (by positivity : 0 < p ^ m)).mpr hm)).const_mul C
  rw [mul_zero] at hgeo
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hgeo
  filter_upwards [hlim.eventually (gt_mem_nhds hb)] with n hn
  have hmn : m * n ≤ ⌊b * q ^ n⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [← mul_div_assoc] at hn
    exact ((div_lt_iff₀ (by positivity : 0 < q ^ n)).mp hn).le
  calc
    _ ≤ q ^ n * (C / p ^ (m * n)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ hp.le hmn)) (by positivity)
    _ = C * (q / p ^ m) ^ n := by rw [div_pow, pow_mul]; ring

end Q484.Crystal
