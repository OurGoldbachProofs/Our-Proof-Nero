import GapsOverlapMertens
import GapsSieveVarAPI

open Filter Finset
open scoped Topology
namespace Gaps.Sieve

theorem rough_log_sum {N : ℕ} (hN : 1 < N) {c : ℝ} (hc : 0 ≤ c) :
    (∑ p ∈ (Finset.Icc 2 ⌊(N:ℝ)^c⌋₊).filter Nat.Prime, (Real.log p / Real.log N)^2 / p) ≤
      2*c^2 := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hln := Real.log_pos hn
  let z := ⌊(N:ℝ)^c⌋₊
  by_cases hz : 2 ≤ z
  · have hzr : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hlog : Real.log z ≤ c * Real.log N := by
      rw [← Real.log_rpow (zero_lt_one.trans hn)]
      exact Real.log_le_log hzr (Nat.floor_le (by positivity))
    have heq : (Icc 2 z).filter Nat.Prime = (z+1).primesBelow := by
      ext p
      simp only [mem_filter,mem_Icc,Nat.mem_primesBelow]
      exact ⟨fun h => ⟨Nat.lt_succ_of_le h.1.2,h.2⟩,
        fun h => ⟨⟨h.2.two_le,Nat.le_of_lt_succ h.1⟩,h.2⟩⟩
    rw [heq]
    calc
      _ ≤ (c / Real.log N) * ∑ p ∈ (z+1).primesBelow, Real.log p / p := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hl,pr⟩ := Nat.mem_primesBelow.mp hp
        have pp : 1 < (p:ℝ) := by exact_mod_cast pr.one_lt
        have lp := Real.log_pos pp
        have cmp : Real.log p / Real.log N ≤ c :=
          (div_le_iff₀ hln).mpr ((Real.log_le_log (zero_lt_one.trans pp)
            (by exact_mod_cast Nat.le_of_lt_succ hl)).trans hlog)
        rw [sq]
        calc
          _ ≤ c * (Real.log p / Real.log N) / p := by gcongr
          _ = _ := by ring
      _ ≤ (c / Real.log N) * (2 * (c * Real.log N)) :=
        mul_le_mul_of_nonneg_left ((Gaps.Overlap.logPrimeSum z hz).trans
          (mul_le_mul_of_nonneg_left hlog (by norm_num))) (by positivity)
      _ = _ := by field_simp
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hz)]
    simp
    positivity

theorem rough_scale_lower (K A : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0<W →
    (W:ℝ) ≤ (Real.log N)^A → (N:ℝ)^(0.99:ℝ) ≤ (N:ℝ)/W*(varB W N)^K := by
  have tl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ((K : ℝ)+1) * A * (Real.log (Real.log n) / Real.log n))
      atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tl).const_mul
      (((K : ℝ)+1) * A)
  filter_upwards [tl.eventually (eventually_ge_atTop 1), eventually_gt_atTop 1,
    hlim.eventually (gt_mem_nhds (show (0:ℝ) < 0.01 by norm_num))] with N hL hn h
  intro W hw hW
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hw
  have hL' : 0 < Real.log N := zero_lt_one.trans_le hL
  have hB : 1/(W:ℝ) ≤ varB W N := by
    have ht : (1:ℝ) ≤ W.totient := by exact_mod_cast Nat.totient_pos.mpr hw
    unfold varB
    calc
      _ ≤ (W.totient:ℝ) / W * 1 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB K)
    (show 0 ≤ (N:ℝ)/W by positivity))
  rw [one_div, inv_pow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← Real.log_le_log_iff (by positivity) hn']
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn',
    Real.log_mul hw'.ne' (by positivity), Real.log_pow]
  have hwlog := Real.log_le_log hw' hW
  rw [Real.log_pow] at hwlog
  change ((K:ℝ)+1) * A * (Real.log (Real.log N) / Real.log N) < 0.01 at h
  rw [← mul_div_assoc,div_lt_iff₀ hL'] at h
  linarith [mul_le_mul_of_nonneg_left hwlog (show 0 ≤ (K:ℝ)+1 by positivity)]

#print axioms rough_log_sum
#print axioms rough_scale_lower
end Gaps.Sieve
