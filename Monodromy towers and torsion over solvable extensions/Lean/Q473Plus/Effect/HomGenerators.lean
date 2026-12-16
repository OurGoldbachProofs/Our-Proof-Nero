import Q473Plus.Effect.IntegerElimination
import Q473Plus.Effect.Isogeny

namespace Q473Plus.Effect.HomGenerators

open Matrix IntegerElimination Isogeny

variable {r k : ℕ}

def units (r : ℕ) (p : Fin (r * r)) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.single (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 1

theorem generate (X : Matrix (Fin r) (Fin r) ℤ) :
    ∃ v, combination (units r) v = X := by
  refine ⟨fun p => X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, ?_⟩
  unfold combination
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin r × Fin r ≃ Fin (r * r))]
  ext i j
  simp only [units, Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.single_apply]
  simp
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

def equation (A B : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    Matrix (Fin r) (Fin r) ℤ →+ ℤ where
  toFun X := (X * A) i j - (B * X) i j
  map_zero' := by simp
  map_add' X Y := by simp only [add_mul, mul_add, Matrix.add_apply]; abel

variable (A B : Fin k → Matrix (Fin r) (Fin r) ℤ)

def equations : List (Matrix (Fin r) (Fin r) ℤ →+ ℤ) :=
  (List.finRange k).flatMap fun b => (List.finRange r).flatMap fun i =>
    (List.finRange r).map fun j => equation (A b) (B b) i j

abbrev table : HomTable := ⟨r, r * r, solve (units r) (equations A B)⟩

theorem intertwines (b : Fin k) (p : Fin (r * r)) :
    (table A B).maps p * A b = B b * (table A B).maps p := by
  ext i j
  apply sub_eq_zero.mp
  have he : equation (A b) (B b) i j ∈ equations A B := by
    apply List.mem_flatMap.mpr
    refine ⟨b, by simp, List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩⟩
  exact sound (units r) (equations A B) _ he p

theorem spans (X : Matrix (Fin r) (Fin r) ℤ) (h : ∀ b, X * A b = B b * X) :
    ∃ v, ∃ a : ℤ, a ≠ 0 ∧ linearCombination (table A B).maps v = a • X := by
  obtain ⟨v, hv⟩ := generate X
  refine ⟨v, ?_⟩
  have hzero : ∀ L ∈ equations A B, L (combination (units r) v) = 0 := by
    intro L hL
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hL
    obtain ⟨i, _, hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
    rw [hv]
    change (X * A b) i j - (B b * X) i j = 0
    rw [h, sub_self]
  obtain ⟨a, ha, he⟩ := IntegerElimination.complete (units r) (equations A B) v hzero
  rw [hv] at he
  exact ⟨a, ha, he⟩

end Q473Plus.Effect.HomGenerators
