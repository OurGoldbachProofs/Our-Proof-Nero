import Q484.General.MatrixChainFamily
import Q484.Criterion.EntryFactors

namespace Q484.General
open Matrix Q484.Criterion

private theorem product_bound {X Y Z : Type} [Fintype X] (A : Matrix Y X ℂ) (B : Matrix X Z ℂ)
    {a b : ℝ} (hb : 0 ≤ b) (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b)
    (i : Y) (j : Z) : ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : X, a*b := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hB k j) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hA i k) hb)
    _ = _ := by simp

theorem endpoint_ranges {X Y Z W Core : Type} [Fintype X] {copies n digits : ℕ}
    (U : Matrix X Z ℂ) (V : Matrix Z X ℂ) (out : Matrix Y X ℂ) (input : Matrix X Y ℂ)
    (e : W → Y) (blocks : Fin n × Bool → Fin copies → Matrix Core Core ℂ)
    {u v R c C B : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hU : ∀ x y, ‖U x y‖ ≤ u) (hV : ∀ x y, ‖V x y‖ ≤ v)
    (ho : ∀ x y, ‖out x y‖ ≤ R) (hi : ∀ x y, ‖input x y‖ ≤ R)
    (hblocks : ∀ t k x y, ‖blocks t k x y‖ ≤ c)
    (hleft : (Fintype.card X : ℝ) * (v * R) ≤ C)
    (hright : (Fintype.card X : ℝ) * (R * u) ≤ C)
    (hcore : c ≤ C) (hB : C + 2 / (2 : ℝ)^digits ≤ B) (hd : C ≤ 2^digits) :
    (∀ i b k x y, EntryRange digits B ((extendLetter blocks i b k)ᵀ x y)) ∧
    (∀ i j, EntryRange digits B ((V * input)ᵀ.submatrix e id i j)) ∧
    ∀ i j, EntryRange digits B ((out * U)ᵀ.submatrix id e i j) := by
  refine ⟨?_,fun i j => entryRange_of_bound
    ((product_bound V input hR hV hi j (e i)).trans hleft) hB hd,
    fun i j => entryRange_of_bound ((product_bound out U hu ho hU (e j) i).trans hright) hB hd⟩
  intro i b k x y
  apply entryRange_of_bound _ hB hd
  apply le_trans _ hcore
  by_cases hi' : i < n
  · simp only [extendLetter, dif_pos hi', Matrix.transpose_apply]
    exact hblocks _ k y x
  · simp [extendLetter,hi',hc]
end Q484.General
