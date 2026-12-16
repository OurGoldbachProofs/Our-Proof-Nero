import Q484.Upper.BoxPhysicalCharge
import Q484.Upper.BoxRegisterCard
import Q484.General.MaskLossBudget
import Q484.General.BoundedLiftBudget
namespace Q484.Upper
open Filter Q484.Scales Q484.Smooth Q484.General
set_option maxHeartbeats 650000

theorem boxRankScale {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k) (cc : ℕ) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let t := Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊)
    let n := k*(3*2^k)
    let w := (waveIndices (gridY (m i))).card
    let U := auxU k (m i)
    1 ≤ R ∧ 0 < U ∧
    w*(n*(8*cc))*(8*U^500) ≤ ⌊R⌋₊^29 ∧
    w*(n*(t*((1+2*cc)+4*cc)))*(4*U^500) ≤ ⌊R⌋₊^29 := by
  have hk' : 0 < k := by omega
  filter_upwards [boxPhysicalCharge h hk', boxRegisterCard h k 1,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop ((8*cc+3:ℕ):ℝ))] with i charge reg hr
  intro R t n w U
  have hl : 8*cc + 3 ≤ ⌊R⌋₊ := Nat.le_floor hr
  have hR : 1 ≤ R := (show (1:ℝ) ≤ ((8*cc+3:ℕ):ℝ) by norm_cast; omega).trans hr
  have hm : 1 ≤ ⌊R⌋₊ := by omega
  have hceil : ⌈R⌉₊ ≤ ⌊R⌋₊^2 := by
    have aux : ⌈R⌉₊ ≤ ⌊R⌋₊+1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one R).le)
    have htwo : 2 ≤ ⌊R⌋₊ := by omega
    nlinarith
  have hbase : w*n*(8*U^500) ≤ ⌊R⌋₊^6 := by
    have han : R ≤ (⌊R⌋₊:ℝ)^2 := (Nat.le_ceil R).trans (by exact_mod_cast hceil)
    have tmp := charge.2.trans (pow_le_pow_left₀ (zero_le_one.trans hR) han 3)
    rw [← pow_mul] at tmp
    exact_mod_cast tmp
  have ht : t ≤ ⌊R⌋₊^4 := reg.1.trans ((Nat.pow_le_pow_left hceil 2).trans_eq (pow_mul _ 2 2).symm)
  refine ⟨hR, lt_of_lt_of_le (show 0 < n by unfold n; positivity) charge.1, ?_, ?_⟩
  · calc
      _ = w*n*(8*U^500)*(8*cc) := by ring
      _ ≤ ⌊R⌋₊^6*⌊R⌋₊ := Nat.mul_le_mul hbase (by omega)
      _ ≤ ⌊R⌋₊^29 := by rw [← pow_succ]; exact Nat.pow_le_pow_right hm (by decide)
  · calc
      _ ≤ w*(n*(t*((1+2*cc)+4*cc)))*(8*U^500) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      _ = w*n*(8*U^500)*t*((1+2*cc)+4*cc) := by ring
      _ ≤ ⌊R⌋₊^6*⌊R⌋₊^4*⌊R⌋₊ := Nat.mul_le_mul (Nat.mul_le_mul hbase ht) (by omega)
      _ ≤ ⌊R⌋₊^29 := by rw [← pow_add, ← pow_succ]; exact Nat.pow_le_pow_right hm (by decide)

theorem boxFactorLoss {R : ℝ} {u X c : ℕ} (hR : 1 ≤ R)
    (h : (u:ℝ)*R^31 ≤ (X:ℝ)*(2*(c:ℝ))) :
    u*⌊R⌋₊^29 ≤ X*(2*c) := by
  have hlo : (⌊R⌋₊:ℝ)^29 ≤ R^31 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hR)) 29).trans
      (pow_le_pow_right₀ hR (by decide))
  exact_mod_cast (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg u)).trans h
end Q484.Upper

