import GapsSieveCRTTotient
import GapsSieveCRTResidue
open Finset
namespace Gaps.Sieve

theorem bv_raw_nonneg {N q : ℕ} (hq : 1 ≤ q) : 0 ≤ crtError N q := by
  have : NeZero q := ⟨by omega⟩
  unfold crtError
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (1 : (ZMod q)ˣ))
  exact abs_nonneg _

theorem bv_raw_bound {N q : ℕ} (hq : 1 ≤ q) (hn : q ≤ N) :
    crtError N q ≤ 10*N*(1+Real.log N)^2/q := by
  have : NeZero q := ⟨by omega⟩
  have hqp : 0 < (q:ℝ) := by positivity
  have hnp : 1 ≤ (N:ℝ) := by exact_mod_cast (hq.trans hn)
  have hqn : (q:ℝ) ≤ N := by exact_mod_cast hn
  have hr : 1 ≤ (1+Real.log N)^2 := one_le_pow₀ (by linarith [Real.log_nonneg hnp])
  have hu : 1 ≤ (N:ℝ)/q := (one_le_div hqp).mpr hqn
  have ht : (N:ℝ)/q ≤ N*(1+Real.log N)^2/q :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hr) hqp.le
  have hπ : (Nat.primeCounting (2*N):ℝ) ≤ 3*N := by
    exact_mod_cast (show Nat.primeCounting (2*N) ≤ 3*N from
      (Nat.count_le Nat.Prime (n:=2*N+1)).trans (by omega))
  have hm : (Nat.primeCounting N:ℝ) ≤ Nat.primeCounting (2*N) := by
    exact_mod_cast Nat.monotone_primeCounting (show N ≤ 2*N by omega)
  have hbound : ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N) / q.totient ≤
      3*N*(1+Real.log N)^2/q := by
    calc
      _ ≤ 3*(N:ℝ) / q.totient :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting N)]) (by positivity)
      _ = 3*N*((q:ℝ)/q.totient)/q := by field_simp
      _ ≤ _ := by gcongr; exact totient_ratio_le hq hn
  rw [mul_assoc, mul_div_assoc] at hbound
  rw [mul_assoc, mul_div_assoc]
  unfold crtError
  refine ciSup_le fun a => ?_
  rw [crtPi_sub, abs_le]
  constructor
  · have nn : 0 ≤ ∑ n ∈ Ioc N (2*N), if (n:ZMod q) = (a:ZMod q) ∧ n.Prime then (1:ℝ) else 0 :=
      sum_nonneg fun _ _ => by split <;> simp
    linarith
  · have lower := div_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg (α:=ℝ) q.totient)
    apply (sub_le_self _ lower).trans
    apply le_trans _ (show (N:ℝ)/q + 1 ≤ 10*(N*(1+Real.log N)^2/q) by linarith)
    apply le_trans _ (sub_le_iff_le_add'.mp (abs_le.mp (crt_plain N q (a:ZMod q).val hq)).2)
    refine sum_le_sum fun n _ => ?_
    split
    · next h =>
      have e : n ≡ (a:ZMod q).val [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (h.1.trans (ZMod.natCast_zmod_val _).symm)
      simp [e]
    · split <;> simp

#print axioms bv_raw_nonneg
#print axioms bv_raw_bound
end Gaps.Sieve
