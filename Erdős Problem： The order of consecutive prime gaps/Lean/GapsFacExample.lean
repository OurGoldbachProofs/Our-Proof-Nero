import GapsFac
open Finset Filter
namespace Gaps.Fac

theorem exact_lower {k K M L : ℕ} (hk : 0 < k) (hm : k ≤ M) (hK : K = M*2^L)
    (mom : FixedMoments k K) :
    k.factorial * Real.exp (-(2*(M:ℝ))) / (2:ℝ)^(1537*k) ≤ Ffix k := by
  rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact (explicit_bound hk hm hK mom).trans_eq (by ac_rfl)

private theorem scale (k : ℕ) (hk : 0 < k) :
    ∃ L : ℕ, 192*(k:ℝ) ≤ Real.log ((k*2^L:ℕ):ℝ) ∧
      Real.log ((k*2^L:ℕ):ℝ) ≤ 192*k+1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have x : 0 ≤ (192*(k:ℝ)-Real.log k)/Real.log 2 := by
    apply div_nonneg _ h2.le
    linarith [Real.log_le_sub_one_of_pos (show 0 < (k:ℝ) by positivity), Nat.cast_nonneg (α := ℝ) k]
  let L := ⌈(192*(k:ℝ)-Real.log k)/Real.log 2⌉₊
  refine ⟨L,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have lo : 192*(k:ℝ)-Real.log k ≤ (L:ℝ)*Real.log 2 := (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hi : (L:ℝ)-1 < (192*(k:ℝ)-Real.log k)/Real.log 2 := by
    unfold L
    linarith [Nat.ceil_lt_add_one x]
  constructor
  · linarith
  · linarith [(lt_div_iff₀ h2).mp hi, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem dyadic_bounds {k r L : ℕ} (hr : 1537 ≤ r) (hk : k = 216*2^r)
    (mom : FixedMoments k (k*2^L)) :
    (216 / Real.exp 3 * 2^(r-1537))^k ≤ (Ffix k : ℝ) ∧
      (2:ℝ)^((r-1534)*k) < (216 / Real.exp 3 * 2^(r-1537))^k := by
  have kp : (0:ℝ) < k := by rw [hk]; positivity
  have kpr : 0 < k := by exact_mod_cast kp
  have h := explicit_bound (L := L) kpr le_rfl rfl mom
  have hf : (0:ℝ) < k.factorial := by positivity
  have f : (0:ℝ) < Ffix k := pos_of_mul_pos_right (hf.trans_le h) (by positivity)
  have l := Real.log_le_log hf h
  rw [Real.log_mul (by positivity) f.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at l
  have hfac := Real.log_le_log (by positivity)
    ((div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k))
  have hklog : Real.log (k:ℝ) = Real.log 216 + (r:ℝ)*Real.log 2 := by
    rw [hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
  rw [Real.log_pow,Real.log_mul (Real.exp_pos _).ne' hf.ne',Real.log_exp,hklog] at hfac
  have r' : 1534 ≤ r := by omega
  have a : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have b : Real.log 216 = 3 * Real.log 3 + 3 * Real.log 2 := by
    rw [show (216:ℝ) = 3^3 * 2^3 by norm_num,Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
  constructor
  · apply (Real.log_le_log_iff (by positivity) f).mp
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,Nat.cast_sub hr,Nat.cast_ofNat]
    linarith only [l,hfac]
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),
      Real.log_div (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,Nat.cast_mul,
      Nat.cast_sub r',Nat.cast_sub hr,Nat.cast_ofNat,Nat.cast_ofNat,b]
    linarith only [mul_lt_mul_of_pos_left a kp]

theorem dyadic_eventual (sieve : ∀ᶠ k : ℕ in atTop, ∀ K : ℕ, 216 ∣ K →
      192*(k:ℝ) ≤ Real.log K → Real.log K ≤ 192*k+1 → FixedMoments k K) :
    ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, k = 216*2^r →
      (216 / Real.exp 3 * 2^(r-1537))^k ≤ (Ffix k : ℝ) ∧
      (2:ℝ)^((r-1534)*k) < (216 / Real.exp 3 * 2^(r-1537))^k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 sieve
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1537] with r hn hr
  intro k hk
  obtain ⟨L,a,b⟩ := scale k (by rw [hk]; positivity)
  have large : N ≤ k := by
    rw [hk]
    have := Nat.lt_two_pow_self (n := r)
    omega
  exact dyadic_bounds hr hk (hN k large (k*2^L)
    (dvd_mul_of_dvd_left (by rw [hk]; exact dvd_mul_right _ _) _) a b)

#print axioms exact_lower
#print axioms dyadic_eventual
end Gaps.Fac
