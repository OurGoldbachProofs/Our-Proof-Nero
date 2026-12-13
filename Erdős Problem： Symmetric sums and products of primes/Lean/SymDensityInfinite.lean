import SymAlternateCount
import SymSieveCheb
open Filter Topology
namespace SymPrime
open Real

private theorem prime_cast_positive (n : ℕ) : (0:ℝ) < p n := by
  exact_mod_cast (Nat.prime_nth_prime (n-1)).pos

private theorem tail_log_prime {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (p n) - ε * n < 0 := by
  obtain ⟨C,hC,h⟩ := SymSieve.nth_prime_bound
  have lim : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,lim.eventually_lt_const (show (0:ℝ) < ε/3 by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)] with n hn hl hc
  have hp := prime_cast_positive n
  have hpn : (0:ℝ) < n := hC.trans_le hc
  have growth : (p n:ℝ) ≤ (n:ℝ)^3 := by
    calc
      (p n:ℝ) ≤ Nat.nth Nat.Prime n :=
        Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le n 1))
      _ ≤ C * n * log n := hn
      _ ≤ C * n * n := mul_le_mul_of_nonneg_left
        (by linarith [log_le_sub_one_of_pos hpn]) (by positivity)
      _ ≤ (n:ℝ) * n * n := by gcongr
      _ = (n:ℝ)^3 := by ring
  have a := log_le_log hp growth
  rw [log_pow] at a
  norm_num at a
  linarith [(div_lt_iff₀ hpn).mp hl]

/-- A supporting line for the logarithms of the primes. -/
theorem exists_good_after (N : ℕ) : ∃ k : ℕ, N < k ∧ goodPrime k := by
  have ht : log (p N) < log (p (N+2)) :=
    log_lt_log (prime_cast_positive N)
      (Nat.cast_lt.mpr (Nat.nth_strictMono Nat.infinite_setOfPred_prime
        (show N-1 < N+2-1 by omega)))
  let ε := (log (p (N+2)) - log (p N)) / (2 * ((N+2:ℕ):ℝ))
  have he : 0 < ε := div_pos (sub_pos.mpr ht) (by positivity)
  let f (k : ℕ) := log (p k) - ε*k
  have step : log (p N) < f (N+2) := by
    dsimp only [f,ε]
    field_simp
    linarith
  have hpos : 0 ≤ log (p N) := log_nonneg (by
    exact_mod_cast (Nat.prime_nth_prime (N-1)).one_le)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (tail_log_prime he)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.range (m+N+3)) f
    ⟨N+2,Finset.mem_range.mpr (by omega)⟩
  have hv : log (p N) < f k := step.trans_le (hk _ (Finset.mem_range.mpr (by omega)))
  have peak (j : ℕ) : f j ≤ f k := by
    by_cases hj : j < m+N+3
    · exact hk j (Finset.mem_range.mpr hj)
    · exact ((hm j (by omega)).le.trans hpos).trans hv.le
  have nk : N < k := by
    by_contra! le
    have hk' : p k ≤ p N :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right le 1)
    have hle := log_le_log (prime_cast_positive k) (Nat.cast_le.mpr hk')
    exact hv.not_ge ((sub_le_self _ (mul_nonneg he.le (Nat.cast_nonneg k))).trans hle)
  refine ⟨k,nk,by omega,?_⟩
  intro i hi hik
  have ha := peak (k-i)
  have hb := peak (k+i)
  dsimp only [f] at ha hb
  rw [Nat.cast_sub hik.le] at ha
  rw [Nat.cast_add] at hb
  have hl : log ((p (k-i):ℝ) * p (k+i)) ≤ log ((p k:ℝ)^2) := by
    rw [log_mul (prime_cast_positive _).ne' (prime_cast_positive _).ne',log_pow]
    norm_num
    linarith
  have hprod : (p (k-i):ℝ) * p (k+i) ≤ (p k:ℝ)^2 :=
    (log_le_log_iff (mul_pos (prime_cast_positive _) (prime_cast_positive _))
      (pow_pos (prime_cast_positive _) 2)).mp hl
  exact lt_of_le_of_ne (sub_nonneg.mpr hprod) (product_ne_zero hi hik).symm

theorem good_primes_infinite : Set.Infinite {k | goodPrime k} := by
  intro fin
  obtain ⟨N,hN⟩ := fin.bddAbove
  obtain ⟨k,hk,hkg⟩ := exists_good_after N
  exact hk.not_ge (hN (show k ∈ {x | goodPrime x} from hkg))

theorem infinitely_many_no_changes : Set.Infinite {k | 0 < k ∧ (changes k).card = 0} := by
  apply good_primes_infinite.mono
  intro k hk
  refine ⟨hk.1,Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro i hi
  obtain ⟨hi',hi0,hil,neg⟩ := Finset.mem_filter.mp hi
  exact neg.not_ge (mul_pos (hk.2 i hi0 (Finset.mem_range.mp hi')) (hk.2 (i+1) (by omega) hil)).le

#print axioms good_primes_infinite
#print axioms infinitely_many_no_changes
end SymPrime
