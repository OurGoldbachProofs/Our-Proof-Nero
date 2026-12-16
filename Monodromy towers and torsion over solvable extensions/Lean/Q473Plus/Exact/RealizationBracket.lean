import Q473Plus.Exact.Bracket
import Q473Plus.Exact.RealizationAway
import Q473Plus.Exact.RealizationDepth

namespace Q473Plus.Exact.Words

open Matrix
variable {n : ℕ} {R : Type*} [CommRing R]

def matrixBracket (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R]
      Matrix (Fin n) (Fin n) R where
  toFun A :=
    { toFun := fun B => A * B - B * A
      map_add' := by intro B C; simp only [mul_add,add_mul]; abel
      map_smul' := by intro r B; simp [mul_smul_comm,smul_mul_assoc,smul_sub] }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro C
    change (A+B)*C-C*(A+B) = (A*C-C*A)+(B*C-C*B)
    simp only [mul_add,add_mul]
    abel
  map_smul' := by
    intro r A
    apply LinearMap.ext
    intro B
    change (r • A)*B-B*(r • A) = r • (A*B-B*A)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem matrixBracket_apply (A B : Matrix (Fin n) (Fin n) R) :
    matrixBracket R n A B = A * B - B * A := rfl

def traceless (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) :=
  (Matrix.traceLinearMap (Fin n) R R).ker

theorem single_product (i j k l : Fin n) (a b : R) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a*b) else 0 := by
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · by_cases hj : j = k
    · subst k
      simp [Matrix.single_apply,ite_mul,mul_ite]
      split_ifs <;> simp_all
    · simp [Matrix.single_apply,hj,Ne.symm hj]
  · intro z _ h
    simp [Matrix.single_apply,Ne.symm h]
  · simp

theorem bracket_off (i k j : Fin n) (hij : i ≠ j) (a b : R) :
    matrixBracket R n (Matrix.single i k a) (Matrix.single k j b) =
      Matrix.single i j (a*b) := by
  rw [matrixBracket_apply,single_product,single_product]
  simp [hij.symm]

theorem bracket_diag (i k : Fin n) (a b : R) :
    matrixBracket R n (Matrix.single i k a) (Matrix.single k i b) =
      Matrix.single i i (a*b) - Matrix.single k k (a*b) := by
  rw [matrixBracket_apply,single_product,single_product]
  simp [mul_comm]

theorem trace_decompose (S : Submodule R (Matrix (Fin n) (Fin n) R))
    (A : Matrix (Fin n) (Fin n) R) (hA : A.trace = 0) (o : Fin n)
    (off : ∀ i j, i ≠ j → Matrix.single i j (A i j) ∈ S)
    (diag : ∀ i, Matrix.single i i (A i i) - Matrix.single o o (A i i) ∈ S) :
    A ∈ S := by
  have h : ∑ i, ((∑ j, Matrix.single i j (A i j)) - Matrix.single o o (A i i)) ∈ S := by
    apply S.sum_mem
    intro i _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_comm,add_sub_assoc]
    refine S.add_mem (S.sum_mem ?_) (diag i)
    intro j hj
    exact off i j (Finset.mem_erase.mp hj).1.symm
  have eq : (∑ i, ∑ j, Matrix.single i j (A i j)) = A := by
    ext x y
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel]
  have zero : (∑ i, Matrix.single o o (A i i)) = 0 := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.single_apply,Matrix.zero_apply]
    split_ifs
    · exact hA
    · simp
  rwa [Finset.sum_sub_distrib,eq,zero,sub_zero] at h

theorem sl_perfect (R : Type*) [CommRing R] (hn : 3 ≤ n) :
    bracketSpan (matrixBracket R n) (traceless R n) = traceless R n := by
  have mem (i j : Fin n) (hij : i ≠ j) (a : R) :
      Matrix.single i j a ∈ traceless R n := by
    change (Matrix.single i j a).trace = 0
    simp [Matrix.trace,Matrix.single_apply]
    apply Finset.sum_eq_zero
    intro k _
    split
    · rename_i h
      exact (hij (h.1.trans h.2.symm)).elim
    · rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨A,_,B,_,rfl⟩
    change (matrixBracket R n A B).trace = 0
    rw [matrixBracket_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · intro A hA
    let o : Fin n := ⟨0,by omega⟩
    apply trace_decompose _ A hA o
    · intro i j hij
      obtain ⟨k,hik,hjk⟩ := third_index hn i j
      exact Submodule.subset_span ⟨_,mem i k hik (A i j),_,mem k j hjk.symm 1,
        by rw [bracket_off i k j hij,mul_one]⟩
    · intro i
      by_cases hi : i = o
      · rw [hi,sub_self]
        exact Submodule.zero_mem _
      exact Submodule.subset_span ⟨_,mem i o hi (A i i),_,mem o i (Ne.symm hi) 1,
        by rw [bracket_diag,mul_one]⟩

end Q473Plus.Exact.Words
