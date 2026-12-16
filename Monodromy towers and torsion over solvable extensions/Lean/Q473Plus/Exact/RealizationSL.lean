import Q473Plus.Exact.RealizationBracket
import Q473Plus.Exact.RealizationWeights
import Q473Plus.Exact.RealizationLift

namespace Q473Plus.Exact.Words

open Matrix
variable {n : ℕ} {R : Type*} [CommRing R]

def weightSL (p : R) (n t : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.trace = 0 ∧ ∀ i j, p ^ cost t i j ∣ A i j}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    exact ⟨by rw [Matrix.trace_add,hA.1,hB.1,add_zero],
      fun i j => dvd_add (hA.2 i j) (hB.2 i j)⟩
  smul_mem' := by
    intro r A hA
    exact ⟨by rw [Matrix.trace_smul,hA.1,smul_zero],
      fun i j => dvd_mul_of_dvd_right (hA.2 i j) r⟩

theorem weightSL_iff (p : R) (t : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    A ∈ weightSL p n t ↔
      A.trace = 0 ∧ ∃ X, A = weighted p (t/n) (t%n) X := by
  constructor
  · rintro ⟨hA,h⟩
    choose X hx using h
    exact ⟨hA,Matrix.of X,Matrix.ext fun i j => hx i j⟩
  · rintro ⟨hA,X,rfl⟩
    exact ⟨hA,fun i j => ⟨X i j,rfl⟩⟩

theorem upper_bracket (p : R) (n t : ℕ) :
    bracketSpan (matrixBracket R n) (weightSL p n t) ≤ weightSL p n (t+t) := by
  have bound (A B : Matrix (Fin n) (Fin n) R)
      (hA : A ∈ weightSL p n t) (hB : B ∈ weightSL p n t) (i j : Fin n) :
      p ^ cost (t+t) i j ∣ (A*B) i j := by
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro k _
    apply dvd_trans (pow_dvd_pow p (cost_add t t i k j))
    rw [pow_add]
    exact mul_dvd_mul (hA.2 i k) (hB.2 k j)
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,B,hB,rfl⟩
  rw [matrixBracket_apply]
  exact ⟨by rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self],
    fun i j => dvd_sub (bound A B hA hB i j) (bound B A hB hA i j)⟩

theorem cost_diag (t : ℕ) (i j : Fin n) : cost t i i = cost t j j := by
  apply le_antisymm <;> rw [cost_le] <;>
    have hi := (cost_le t i i _).mp le_rfl <;>
    have hj := (cost_le t j j _).mp le_rfl <;> omega

theorem weight_single (p : R) (t : ℕ) (i j : Fin n) (hij : i ≠ j) (b : R) :
    Matrix.single i j (p ^ cost t i j * b) ∈ weightSL p n t := by
  constructor
  · simp [Matrix.trace,Matrix.single_apply]
    apply Finset.sum_eq_zero
    intro k _
    split
    · rename_i h
      exact (hij (h.1.trans h.2.symm)).elim
    · rfl
  · intro x y
    rw [Matrix.single_apply]
    split
    · rename_i h
      rw [← h.1, ← h.2]
      exact dvd_mul_right _ _
    · exact dvd_zero _

theorem weight_diagonal (p : R) (t : ℕ) (i j : Fin n) (b : R) :
    Matrix.single i i (p ^ cost t i i * b) - Matrix.single j j (p ^ cost t i i * b)
      ∈ weightSL p n t := by
  constructor
  · simp
  · intro x y
    rw [Matrix.sub_apply]
    apply dvd_sub
    · rw [Matrix.single_apply]
      split
      · rename_i h
        rw [← h.1,← h.2]
        exact dvd_mul_right _ _
      · exact dvd_zero _
    · rw [Matrix.single_apply]
      split
      · rename_i h
        rw [← h.1,← h.2,cost_diag t j i]
        exact dvd_mul_right _ _
      · exact dvd_zero _

end Q473Plus.Exact.Words
