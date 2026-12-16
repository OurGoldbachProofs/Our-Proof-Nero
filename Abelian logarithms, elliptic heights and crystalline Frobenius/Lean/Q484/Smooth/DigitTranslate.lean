import Q484.Smooth.DigitWord
import Q484.Tensor.Rank

namespace Q484.Smooth

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

theorem translationProduct (T : ℤ → Matrix Y Y ℂ) (h₀ : T 0 = 1)
    (hadd : ∀ a b, T (a+b) = T a * T b) {k : ℕ} (f : Fin k → ℤ) :
    (List.ofFn (fun j => T (f j))).prod = T (∑ j, f j) := by
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, hadd]
    exact congrArg (fun M => T (f 0) * M) (ih (fun j => f j.succ))

theorem digitProductRank {k r : ℕ} (A B : Fin k → Matrix Y Y ℂ)
    (h : ∀ j, (A j - B j).rank ≤ r) :
    ((List.ofFn A).prod - (List.ofFn B).prod).rank ≤ k*r := by
  have hd := Q484.Tensor.wordCorrectionRank (List.ofFn (fun j => (A j, B j)))
  simp only [List.map_ofFn, Function.comp_def] at hd
  refine hd.trans ?_
  clear hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, Nat.succ_mul, Nat.add_comm (k*r)]
    exact Nat.add_le_add (h 0) (ih (fun j => A j.succ) (fun j => B j.succ)
      (fun j => h j.succ))

/-- Line 515. The list order is least significant digit first. -/
theorem digitTranslate (T : ℤ → Matrix Y Y ℂ) (h₀ : T 0 = 1)
    (hadd : ∀ a b, T (a+b) = T a * T b)
    {m k : ℕ} (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m^k) :
    ∃ d : Fin k → ℤ, (∀ j, (d j).natAbs < m) ∧
      (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
      (List.ofFn (fun j => T (∏ i, digitFactor m (d j) j i))).prod = T u ∧
      ∀ (A : Fin k → Matrix Y Y ℂ) (r : ℕ),
        (∀ j, (A j - T (∏ i, digitFactor m (d j) j i)).rank ≤ r) →
        ((List.ofFn A).prod - T u).rank ≤ k*r := by
  obtain ⟨d, hd, hf, he⟩ := digitWord hm u hu
  have ht := translationProduct T h₀ hadd (fun j => ∏ i, digitFactor m (d j) j i)
  rw [← he] at ht
  refine ⟨d, hd, hf, ht, ?_⟩
  intro A r hr
  rw [← ht]
  exact digitProductRank A (fun j => T (∏ i, digitFactor m (d j) j i)) hr

end Q484.Smooth
