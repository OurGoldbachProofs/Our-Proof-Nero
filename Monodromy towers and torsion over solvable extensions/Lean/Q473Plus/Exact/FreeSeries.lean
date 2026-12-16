import Q473Plus.Exact.RawTable
namespace Q473Plus.Exact
open Finset PowerSeries
variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra ℚ_[p] A]

noncomputable def expWordSeries (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] A]
    (x y : A) : ExpWord → PowerSeries A
  | .letter a => PowerSeries.mk fun n => (n.factorial : ℚ_[p])⁻¹ • (a.eval x y)^n
  | .mul a b => expWordSeries p x y a * expWordSeries p x y b

theorem raw_series (x y : A) (a : ExpWord) (n : ℕ) :
    a.table.raw p x y n = coeff n (expWordSeries p x y a) := by
  induction a generalizing n with
  | letter a =>
    simp [expWordSeries,ExpWord.table,WordTable.raw,rawBlock,List.prod_replicate]
  | mul a b ha hb =>
    simp only [ExpWord.table,WordTable.raw_mul,rawConv,ha,hb,expWordSeries,coeff_mul]

theorem constant_word (x y : A) (a : ExpWord) :
    coeff 0 (expWordSeries p x y a) = 1 := by
  induction a with
  | letter a => simp [expWordSeries]
  | mul a b ha hb =>
    rw [expWordSeries,coeff_mul]
    simp [ha,hb]

theorem raw_power (x y : A) (a : ExpWord) (k n : ℕ) :
    (a.table.power k).raw p x y n = coeff n ((expWordSeries p x y a - 1)^k) := by
  induction k generalizing n with
  | zero =>
    by_cases h : n = 0
    · subst n; simp [WordTable.raw,WordTable.power,rawBlock]
    · simp [WordTable.raw,WordTable.power,h,coeff_one]
  | succ k ih =>
    rw [WordTable.power,WordTable.raw_mul,pow_succ,coeff_mul]
    apply sum_congr rfl
    intro ij _
    rw [ih]
    congr 1
    by_cases h : ij.2 = 0
    · rw [h,map_sub,constant_word];simp [WordTable.raw]
    · rw [map_sub,coeff_one,if_neg h,sub_zero,← raw_series]
      simp [WordTable.raw,h]

noncomputable def logPart (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] A]
    (f : PowerSeries A) (n : ℕ) :=
  ∑ k ∈ Icc 1 n, ((-1 : ℚ_[p])^(k+1) / k) • coeff n ((f-1)^k)

theorem raw_log_part (x y : A) (a : ExpWord) (n : ℕ) :
    rawLog p a x y n = logPart p (expWordSeries p x y a) n := by
  unfold rawLog logPart
  apply sum_congr rfl
  intro k _
  rw [← raw_power]
  rfl
end Q473Plus.Exact
