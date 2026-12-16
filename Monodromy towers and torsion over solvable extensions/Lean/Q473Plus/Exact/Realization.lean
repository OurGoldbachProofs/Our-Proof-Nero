import Q473Plus.Exact.Words

namespace Q473Plus.Exact.Words

open Matrix

variable {I R : Type*} [DecidableEq I] [Fintype I] [CommRing R]

/-- Last column, negative first row, and the extra column read by the middle
vector. The coefficients allow vanishing wherever the row minimum is missed. -/
def readout (first last middle : I) (coeff : I → R)
    (X Y : Matrix I I R) : (I → R) × (I → R) :=
  (fun i => X i last + coeff i * Y i middle, fun j => -X first j)

theorem prescribe (first last middle : I) (hm : middle ≠ first)
    (hl : middle ≠ last) (x y : I → R) (rel : x first + y last = 0) :
    ∃ X : Matrix I I R, X.trace = 0 ∧ (∀ i, X i last = x i) ∧
      ∀ j, -X first j = y j := by
  let A : Matrix I I R := Matrix.of fun i j => if j = last then x i
    else if i = first then -y j else 0
  refine ⟨A - Matrix.single middle middle A.trace, ?_, ?_, ?_⟩
  · simp
  · intro i
    simp [A, Matrix.single_apply, hl]
  · intro j
    by_cases he : j = last
    · subst j
      simp [A, Matrix.single_apply, hm, eq_neg_of_add_eq_zero_left rel]
    · simp [A, Matrix.single_apply, hm, he]

theorem readout_iff (first last middle : I) (hm : middle ≠ first)
    (hl : middle ≠ last) (coeff : I → R) (x y : I → R) :
    (∃ X Y : Matrix I I R, X.trace = 0 ∧ Y.trace = 0 ∧
      readout first last middle coeff X Y = (x, y)) ↔
    ∃ c : R, x first + y last = coeff first * c := by
  constructor
  · rintro ⟨X,Y,_,_,e⟩
    have hx := congrFun (congrArg Prod.fst e) first
    have hy := congrFun (congrArg Prod.snd e) last
    change X first last + coeff first * Y first middle = x first at hx
    change -X first last = y last at hy
    exact ⟨Y first middle, by rw [← hx, ← hy]; ring⟩
  · rintro ⟨c,hc⟩
    let Y : Matrix I I R := Matrix.single first middle c
    obtain ⟨X,ht,hx,hy⟩ := prescribe first last middle hm hl
      (fun i => x i - coeff i * Y i middle) y (by
        simp only [Y, Matrix.single_apply, true_and, ite_true]
        rw [← hc]
        ring)
    refine ⟨X, Y, ht, ?_, ?_⟩
    · simp [Y, Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      apply Finset.sum_eq_zero
      intro i _
      split
      · rename_i h
        exact (hm (h.2.trans h.1.symm)).elim
      · rfl
    · apply Prod.ext
      · funext i
        exact (show X i last + coeff i * Y i middle = x i by rw [hx, sub_add_cancel])
      · exact funext hy

/-- The value of the middle-column coefficient at the first row controls
the entire image, irrespective of the other entries of that column. -/
theorem readout_binary (first last middle : I) (hm : middle ≠ first)
    (hl : middle ≠ last) (coeff : I → R) (x y : I → R) (s n : ℕ)
    (hc : coeff first = if s ≤ (n + 1) / 2 - 1 then 1 else 0) :
    (∃ X Y : Matrix I I R, X.trace = 0 ∧ Y.trace = 0 ∧
      readout first last middle coeff X Y = (x, y)) ↔
    s ≤ (n + 1) / 2 - 1 ∨ x first + y last = 0 := by
  rw [readout_iff first last middle hm hl, hc]
  split <;> simp_all

end Q473Plus.Exact.Words
