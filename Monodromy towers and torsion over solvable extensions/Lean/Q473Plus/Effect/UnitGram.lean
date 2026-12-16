import Q473Plus.Effect.SplitCoordinates

namespace Q473Plus.Effect.Swap

variable {J K : Type} [Field K] (C : Coordinates J)

def flipIndex (t : ℕ × ℕ × ℕ) := (t.1,t.2.2,t.2.1)

variable (closed : ∀ t ∈ C.units, flipIndex t ∈ C.units)

def flipUnit (t : C.units) : C.units :=
  ⟨flipIndex t.val, closed _ t.property⟩

def blockGram : Matrix C.units C.units K :=
  Matrix.of fun u v => if flipUnit C closed u = v then (C.mult u.val.1 : K) else 0

def blockInverse : Matrix C.units C.units K :=
  Matrix.of fun u v => if flipUnit C closed u = v then (C.mult u.val.1 : K)⁻¹ else 0

theorem blockGram_inverse (hn : ∀ t : C.units, (C.mult t.val.1 : K) ≠ 0) :
    (blockGram C closed : Matrix _ _ K) * blockInverse C closed = 1 := by
  ext u v
  have hh : flipUnit C closed (flipUnit C closed u) = u := rfl
  have he : (flipUnit C closed u).val.1 = u.val.1 := rfl
  rw [Matrix.mul_apply]
  simp only [blockGram, blockInverse, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hh, he, Matrix.one_apply]
  split <;> simp [hn u]

theorem standardDual_formula [DecidableEq J] (u : C.units) :
    (standardDual C u : Matrix J J K) =
      ∑ v, (blockInverse C closed : Matrix _ _ K) u v • standard C v := by
  ext i j
  simp only [standardDual, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, blockInverse, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [mul_comm]
  rfl

end Q473Plus.Effect.Swap
