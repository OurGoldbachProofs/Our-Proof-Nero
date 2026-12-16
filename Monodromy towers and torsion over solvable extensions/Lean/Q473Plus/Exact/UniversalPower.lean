import Q473Plus.Exact.UniversalLists
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]

theorem table_series (x y : A) (a : ExpWord) : a.table.eval p x y = a.series p x y := by
  induction a with
  | letter a =>
    funext n
    simp [ExpWord.series,ExpWord.table,WordTable.eval,BlockWord.eval,expCoeffs,List.prod_replicate]
  | mul a b ha hb =>
    funext n
    rw [ExpWord.table,WordTable.eval_mul,ha,hb,ExpWord.series]

theorem table_power (x y : A) (a : ExpWord) (k : ℕ) :
    (a.table.power k).eval p x y = logPower (a.series p x y) k := by
  induction k with
  | zero =>
    funext n
    by_cases h : n = 0
    · subst n; simp [WordTable.eval,WordTable.power,BlockWord.eval,logPower]
    · simp [WordTable.eval,WordTable.power,logPower,h]
  | succ k ih =>
    funext n
    rw [WordTable.power,WordTable.eval_mul,ih,logPower]
    congr 1
    funext m
    rw [positivePart,← table_series (p := p) x y a]
    by_cases h : m = 0 <;> simp [WordTable.eval,h]

theorem universal_log (a : ExpWord) (n : ℕ) (x y : A) :
    logCoefficient p (a.series p x y) n =
      ∑ k ∈ Icc 1 n, ((-1 : ℚ_[p])^(k+1) / k) •
        (((a.table.power k) n).map (BlockWord.eval p x y)).sum := by
  unfold logCoefficient
  apply Finset.sum_congr rfl
  intro k _
  rw [← table_power]
  rfl
end Q473Plus.Exact
