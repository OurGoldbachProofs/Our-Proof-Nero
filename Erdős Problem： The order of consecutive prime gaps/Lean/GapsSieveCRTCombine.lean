import GapsSieveCRTFibres
import GapsSieveCRTWeight
open Finset Filter
namespace Gaps.Sieve
theorem crt_log_pow (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 + Real.log N)^C ≤ (N:ℝ)^δ := by
  have lt : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t := tendsto_atTop_add_const_left atTop (1:ℝ) lt
  filter_upwards [eventually_ge_atTop 1,lt.eventually (eventually_ge_atTop 1),
      t.eventually (Real.isLittleO_log_id_atTop.bound
        (show 0 < δ/(2*((C:ℝ)+1)) by positivity))] with N hn hl h
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  change ‖Real.log (1+Real.log N)‖ ≤ δ/(2*((C:ℝ)+1)) * ‖1+Real.log N‖ at h
  have a : 0 < 1+Real.log N := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos a,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow pn]
  have b := Real.log_nonneg (show 1 ≤ 1+Real.log N by linarith)
  rw [abs_of_nonneg b] at h
  nlinarith

theorem unweighted_error (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ((Fin K→ℕ) × (Fin K→ℕ)),
      (∀ z ∈ D, tupleFree z) →
      (∀ z ∈ D, (modulus z:ℝ) ≤ (N:ℝ)^(0.91:ℝ)) →
      ∑ z ∈ D,(2:ℝ)^(modulus z).primeFactors.card ≤ (N:ℝ)^(0.96:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,crt_log_pow (2^(2*K+1)) (δ := 0.05)
    (by norm_num)] with N hn h D hf hm
  let X := ⌊(N:ℝ)^(0.91:ℝ)⌋₊
  have base : (1:ℝ) ≤ N := by exact_mod_cast hn
  have pn : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one base
  have hX : (X:ℝ) ≤ (N:ℝ)^(0.91:ℝ) := Nat.floor_le (by positivity)
  have lo : 1 ≤ X := Nat.le_floor (by simpa using Real.one_le_rpow base (show (0:ℝ) ≤ 0.91 by norm_num))
  have hx : (1:ℝ) ≤ X := by exact_mod_cast lo
  have hi : (X:ℝ) ≤ N := hX.trans ((Real.rpow_le_rpow_of_exponent_le base
    (show (0.91:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have m := modulus_weighted D hf X (fun z hz => Nat.le_floor (hm z hz))
    (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [mul_one] at m
  refine (m.trans (omega_average _ _)).trans ?_
  calc
    _ ≤ (N:ℝ)^(0.91:ℝ) * (1 + Real.log N)^(2^(2*K+1):ℕ) := by
      have := Real.log_nonneg hx
      exact mul_le_mul hX (pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log (by linarith : (0:ℝ)<X) hi) _) _) (by positivity) (by positivity)
    _ ≤ (N:ℝ)^(0.91:ℝ) * (N:ℝ)^(0.05:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← Real.rpow_add pn]; norm_num
#print axioms unweighted_error
end Gaps.Sieve
