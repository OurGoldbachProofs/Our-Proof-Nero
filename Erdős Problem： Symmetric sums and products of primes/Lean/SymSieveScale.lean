import SymSieveCheb
import SymBase
open Filter Real
namespace SymPrime.Sieve

theorem scale (r : ℕ) (_hr : 1 ≤ r) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∃ z X : ℕ, 2 ≤ z ∧ z ≤ N ∧ p (2*N) ≤ N+X ∧
    (X:ℝ) * (1/log z)^(r+1) ≤ K * N / (log N)^r ∧
    (((z^(4*(r+1)):ℕ):ℝ)^8 ≤ (N:ℝ)/(log N)^r) := by
  obtain ⟨C,hC,b⟩ := SymSieve.nth_prime_bound
  let d : ℝ := 64*(r+1:ℝ)
  have hd : 1 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) r]
  have dp : 0 < d := by linarith
  refine ⟨4*C*(2*d)^(r+1),by positivity,?_⟩
  obtain ⟨n₀,hb⟩ := eventually_atTop.1 b
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop n₀,
    t.eventually (eventually_ge_atTop (d * log 2)),
    t.eventually (eventually_ge_atTop (4 * log (4^r * (r.factorial:ℝ))))] with N hn hn' e f
  change d * log 2 ≤ log N at e
  change 4 * log (4^r * (r.factorial:ℝ)) ≤ log N at f
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have lp : 0 < log N := log_pos (by linarith)
  let z := ⌊exp (log N / d)⌋₊
  have zl : 2 ≤ z := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, ← Real.log_le_iff_le_exp (by norm_num)]
    exact (le_div_iff₀ dp).mpr (by linarith)
  have zh : (z:ℝ) ≤ exp (log N / d) := Nat.floor_le (exp_pos _).le
  have zn : z ≤ N := by
    have he := zh.trans ((Real.exp_le_exp.mpr (div_le_self lp.le hd)).trans_eq (Real.exp_log np))
    exact_mod_cast he
  have zp : (2:ℝ) ≤ z := by exact_mod_cast zl
  have zp' : (0:ℝ) < z := by linarith
  have lz : 0 < log z := log_pos (by linarith)
  have lo : log N ≤ 2*d*log z := by
    have hz : exp (log N / d) < z + (1:ℝ) := Nat.lt_floor_add_one _
    have t := Real.log_le_log (exp_pos _) (show exp (log N/d) ≤ (z:ℝ)*z by nlinarith)
    rw [log_exp,log_mul zp'.ne' zp'.ne',div_le_iff₀ dp] at t
    linarith
  refine ⟨z,p (2*N),zl,zn,by omega,?_,?_⟩
  · have bb : (p (2*N):ℝ) ≤ 4*C*N*log N := by
      have bt := hb (2*N-1) (by omega)
      have a : ((2*N-1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show 2*N-1 ≤ 2*N by omega)
      have ap : (1:ℝ) < ((2*N-1:ℕ):ℝ) := by exact_mod_cast (show 1 < 2*N-1 by omega)
      have la : log ((2*N-1:ℕ):ℝ) ≤ log N + log N := by
        rw [← log_mul np.ne' np.ne']
        exact log_le_log (by linarith) (by nlinarith)
      refine bt.trans ?_
      have ax := mul_le_mul (mul_le_mul_of_nonneg_left a hC.le) la (log_pos ap).le (by positivity)
      linarith
    calc
      _ ≤ 4*C*N*log N * (2*d/log N)^(r+1) := by
        have h : 1/log z ≤ 2*d/log N := (div_le_div_iff₀ lz lp).mpr (by linarith)
        gcongr
      _ = _ := by rw [div_pow,pow_succ (log N)]; field_simp
  · have small : (log N)^r ≤ exp (log N/2) := by
      have c : (4:ℝ)^r * r.factorial ≤ exp (log N/4) :=
        (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
      have a := (div_le_iff₀ (by positivity : (0:ℝ) < r.factorial)).mp
        (Real.pow_div_factorial_le_exp (log N/4) (by positivity) r)
      calc
        _ = (log N/4)^r * 4^r := by rw [← mul_pow]; ring_nf
        _ ≤ exp (log N/4) * r.factorial * 4^r := by gcongr
        _ = exp (log N/4) * (4^r * r.factorial) := by ring
        _ ≤ exp (log N/4) * exp (log N/4) := by gcongr
        _ = _ := by rw [← exp_add]; ring_nf
    have zpow : ((z:ℝ)^(4*(r+1)))^8 ≤ exp (log N / 2) := by
      rw [← exp_log zp',← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      have a := (le_div_iff₀ dp).mp ((Real.log_le_iff_le_exp zp').mpr zh)
      unfold d at a
      push_cast
      linarith
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul zpow small (by positivity) (exp_pos _).le).trans_eq
      (by rw [← exp_add,show log N/2+log N/2=log N by ring,exp_log np])

#print axioms scale
end SymPrime.Sieve
