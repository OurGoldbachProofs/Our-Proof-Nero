import Q473Plus.Exact.RealizationAction

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

/-- The actions on e_last and f_first alone generate the entire standard
coordinate lattice. The two matrices can be prescribed independently. -/
theorem standard_action (t : ℕ) (hs : 0 < t % n)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle ≠ first) (hm' : middle ≠ last)
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    z ∈ (coordinateScale p n t).range ↔
    ∃ A B : Matrix (Fin n) (Fin n) ℤ_[p],
      (weighted (p : ℤ_[p]) (t/n) (t%n) A).trace = 0 ∧
      (weighted (p : ℤ_[p]) (t/n) (t%n) B).trace = 0 ∧
      z = (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) B first j) := by
  have hn := first.isLt
  have hlt := (Nat.mod_lt t (by omega : 0 < n)).le
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨A,hA,hx,_⟩ := prescribe first last middle hm hm' u.1
      (fun _ => -u.1 first) (by simp)
    obtain ⟨B,hB,_,hy⟩ := prescribe first last middle hm hm'
      (fun _ => -u.2 last) u.2 (by simp)
    refine ⟨A,B,by rw [weighted_trace _ _ _ hs hlt, hA, mul_zero],
      by rw [weighted_trace _ _ _ hs hlt, hB, mul_zero],?_⟩
    apply Prod.ext
    · funext i
      simp [coordinateScale,weighted,hl,last_column i.isLt hlt,hx]
    · funext j
      simp only [weighted, Matrix.of_apply, hf, first_row j.isLt hlt, ← mul_neg,hy]
      rfl
  · rintro ⟨A,B,_,_,rfl⟩
    refine ⟨(fun i => A i last, fun j => -B first j),?_⟩
    apply Prod.ext
    · funext i
      simp [coordinateScale,weighted,hl,last_column i.isLt hlt]
    · funext j
      simp [coordinateScale,weighted,hf,first_row j.isLt hlt]

theorem col_le_entry {s i j : ℕ} (hi : i < n) (hj : j < n) (hs : s ≤ n) (a : ℕ) :
    colDepth a s j ≤ entryDepth a n s i j := by
  unfold colDepth entryDepth
  split_ifs <;> omega

theorem action_bound (t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (x y : Fin n → ℤ_[p]) :
    (fun i => ∑ j, weighted (p : ℤ_[p]) (t/n) (t%n) A i j * x j,
      fun j => -∑ i, weighted (p : ℤ_[p]) (t/n) (t%n) A i j * y i)
        ∈ (coordinateScale p n t).range := by
  have row (i : Fin n) : (p : ℤ_[p]) ^ rowDepth (t/n) n (t%n) i.val ∣
      ∑ j, weighted (p : ℤ_[p]) (t/n) (t%n) A i j * x j := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (row_le_entry i.isLt j.isLt (Nat.mod_lt t (Nat.zero_le _ |>.trans_lt i.isLt)).le (t/n))) _) _
  have col (j : Fin n) : (p : ℤ_[p]) ^ colDepth (t/n) (t%n) j.val ∣
      -(∑ i, weighted (p : ℤ_[p]) (t/n) (t%n) A i j * y i) := by
    rw [dvd_neg]
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (col_le_entry i.isLt j.isLt (Nat.mod_lt t (Nat.zero_le _ |>.trans_lt j.isLt)).le (t/n))) _) _
  choose u hu using row
  choose v hv using col
  exact ⟨(u,v),Prod.ext (funext fun i => (hu i).symm) (funext fun j => (hv j).symm)⟩

end Q473Plus.Exact.Words
