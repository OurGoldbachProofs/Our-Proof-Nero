import SymBase

open MeasureTheory
namespace SymPrime
noncomputable section
open scoped Classical

theorem unbounded_radius {R : Set ℕ} {ω : Ω} {σ : ℝ}
    (h : ∀ B : ℝ, ¬ bad R σ B ω) (m : ℕ) :
    ∃ i : ℕ, m < i ∧ i ∈ R ∧ 0 < σ * (ω (i:ℤ) + ω (-(i:ℤ))) := by
  by_contra! hn
  apply h (∑ i ∈ Finset.Icc 1 m, (i : ℝ)⁻¹)
  intro N
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi, hr, hs⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_Icc.mpr
    exact ⟨(Finset.mem_Icc.mp hi).1, le_of_not_gt (fun hg => hs.not_ge (hn i hg hr))⟩
  · intros
    positivity

theorem alternating_radii {R : Set ℕ} {ω : Ω}
    (hp : ∀ B : ℝ, ¬ bad R 1 B ω) (hn : ∀ B : ℝ, ¬ bad R (-1) B ω)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, 0 < r n ∧ r n ∈ R ∧
      0 < ((-1 : ℝ)^n * σ) * (ω (r n : ℤ) + ω (-(r n : ℤ))) := by
  have hs (n : ℕ) : (-1 : ℝ)^n * σ = 1 ∨ (-1 : ℝ)^n * σ = -1 := by
    induction n with
    | zero => simpa using hσ
    | succ n ih =>
      rw [pow_succ, mul_neg_one, neg_mul]
      rcases ih with e|e <;> simp [e]
  have h (n m : ℕ) : ∃ i : ℕ, m < i ∧ i ∈ R ∧
      0 < ((-1 : ℝ)^n * σ) * (ω (i:ℤ) + ω (-(i:ℤ))) := by
    rcases hs n with e|e
    · rw [e]; exact unbounded_radius hp m
    · rw [e]; exact unbounded_radius hn m
  choose next hnext using h
  let r : ℕ → ℕ := Nat.rec (next 0 0) (fun n x => next (n+1) x)
  have inc : StrictMono r := strictMono_nat_of_lt_succ fun n => (hnext (n+1) (r n)).1
  refine ⟨r,inc,fun n => ⟨lt_of_lt_of_le (show 0 < r 0 from (hnext 0 0).1)
    (inc.monotone (Nat.zero_le n)),?_⟩⟩
  cases n with
  | zero => exact (hnext 0 0).2
  | succ n => exact (hnext (n+1) (r n)).2

#print axioms alternating_radii
end
end SymPrime
