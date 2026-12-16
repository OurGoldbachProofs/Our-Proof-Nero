import Mathlib

namespace Q484.Compression

variable {K I J : Type*} [Field K]

/-- Factor the error through the coordinates indexed by the charged columns. -/
theorem rank_sub_le_bad_card [Fintype J] (A B : Matrix I J K) (bad : Finset J)
    (agree : ∀ j ∉ bad, ∀ i, A i j = B i j) :
    (A - B).rank ≤ bad.card := by
  classical
  let C : Matrix I bad K := Matrix.of fun i j => A i j.val - B i j.val
  let D : Matrix bad J K := Matrix.of fun k j => if k.val = j then 1 else 0
  have factor : A - B = C * D := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ bad
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : bad)]
      · simp [C, D]
      · intro k _ hk
        have h : k.val ≠ j := fun e => hk (Subtype.ext e)
        simp [D, h]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [agree j hj i]
      · intro k _
        have h : k.val ≠ j := fun e => hj (e ▸ k.property)
        simp [D, h]
  rw [factor]
  exact (Matrix.rank_mul_le_left C D).trans (by simpa using C.rank_le_card_width)

variable {G : Type*} [AddGroup G]

/-- Translation within each rectangle, modelled by a product of cyclic groups. -/
def blockTranslation (δ : G) : Equiv.Perm (I × G) where
  toFun x := (x.1, x.2 + δ)
  invFun x := (x.1, x.2 - δ)
  left_inv x := by simp
  right_inv x := by simp

variable [DecidableEq I] [DecidableEq G]

def cyclicMatrix (δ : G) (c : K) : Matrix (I × G) (I × G) K :=
  Matrix.of fun i j => if i = blockTranslation δ j then c else 0

/-- Lines 700–712. Full interior columns use the retained-frequency rule.
The last partial rectangle and all crossing columns are charged separately. -/
theorem rank_sub_cyclic_le [Fintype I] [Fintype G]
    (A : Matrix (I × G) (I × G) K) (δ : G) (c : K)
    (partialBlock crossing : Finset (I × G))
    (retained : ∀ j ∉ partialBlock, j ∉ crossing → ∀ i,
      A i j = if i = (j.1, j.2 + δ) then c else 0) :
    (A - cyclicMatrix δ c).rank ≤ partialBlock.card + crossing.card := by
  refine (rank_sub_le_bad_card A _ (partialBlock ∪ crossing) ?_).trans
    (Finset.card_union_le _ _)
  intro j hj i
  simp only [Finset.mem_union, not_or] at hj
  exact retained j hj.1 hj.2 i

end Q484.Compression
