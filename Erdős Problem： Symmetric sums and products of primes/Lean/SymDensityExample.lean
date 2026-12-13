import SymDensity
import SymDensityPrimes
open Finset Filter Topology
open scoped Classical
namespace SymPrime

theorem table433 :
    sumDifference 84 1 = -4 ∧ productDifference 84 1 = -1720 ∧
    sumDifference 84 2 = 2 ∧ productDifference 84 2 = 986 ∧
    sumDifference 84 3 = -2 ∧ productDifference 84 3 = -642 := by
  norm_num [sumDifference, productDifference, p81, p82, p83, p84, p85, p86, p87]

theorem example433 :
    logWindow 84 = 3 ∧ p 84 = 433 ∧
    harmonic Set.univ logWindow 84 1 = 1/2 ∧
    harmonic Set.univ logWindow 84 (-1) = 1 + 1/3 ∧
    min (harmonic Set.univ logWindow 84 1) (harmonic Set.univ logWindow 84 (-1)) = 1/2 := by
  have hs : (16:ℝ) < Real.sqrt 433 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 433),Real.sqrt_nonneg 433]
  have hs' : (10:ℝ) < Real.sqrt 433 := by linarith
  have hs'' : (6:ℝ) < Real.sqrt 433 := by linarith
  have pos : (range 84).filter (radius Set.univ logWindow 84 1) = {2} := by
    ext i
    by_cases h : i ≤ 3
    · interval_cases i <;> norm_num [radius,logWindow84, sumDifference, productDifference,
        p81,p82,p83,p84,p85,p86,p87,hs,hs',hs'']
    · simp [radius,logWindow84,h, show i ≠ 2 by omega]
  have neg : (range 84).filter (radius Set.univ logWindow 84 (-1)) = {1,3} := by
    ext i
    by_cases h : i ≤ 3
    · interval_cases i <;> norm_num [radius,logWindow84, sumDifference, productDifference,
        p81,p82,p83,p84,p85,p86,p87,hs,hs',hs'']
    · simp [radius,logWindow84,h, show i ≠ 1 by omega, show i ≠ 3 by omega]
  norm_num [logWindow84, p84, harmonic, pos, neg, min_def]

theorem exclusions433 : ¬ goodPrime 84 ∧ ¬ midpointConvex 84 := by
  obtain ⟨_,hp,hs,_⟩ := table433
  constructor
  · intro h
    have := h.2 1 (by norm_num) (by norm_num)
    linarith
  · intro h
    have := h.2 2 (by norm_num) (by norm_num)
    linarith

theorem logWindow_pos (k : ℕ) : 0 < logWindow k := by
  unfold logWindow
  split
  · next hk =>
    have hlog : (2:ℝ) ≤ Real.log k := by
      apply (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < k)).mpr
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by simpa using Real.exp_nat_mul 1 2
      rw [he]
      have lb : (8:ℝ) ≤ k := by exact_mod_cast hk
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2).trans
        (le_trans (by norm_num) lb)
    have h := Nat.le_floor (n := 2) (by simpa using hlog)
    omega
  · exact zero_lt_one

theorem logWindow_tendsto : Tendsto logWindow atTop atTop := by
  have ht : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop 8, ht.eventually (eventually_ge_atTop (↑(n+1 : ℕ) : ℝ))] with k hk ht'
  rw [logWindow, if_pos hk]
  have h := Nat.le_floor ht'
  omega

#print axioms exclusions433
#print axioms logWindow_tendsto
#print axioms table433
#print axioms example433
end SymPrime
