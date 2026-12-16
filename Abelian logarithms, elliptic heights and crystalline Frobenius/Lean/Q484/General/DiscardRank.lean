import Q484.Local.Boundary
import Q484.Tensor.Rank
import Q484.Local.RankMinor
import Q484.Smooth.WaveTransfer

namespace Q484.General
open Q484.Local Q484.Smooth Q484.Tensor
variable {F K X Ξ T : Type} [Field F] [Field K] [Fintype X] [DecidableEq X]

theorem mapped_difference_rank (σ : F →+* K) (A B : Matrix X X F) :
    (A.map σ - B.map σ).rank ≤ (A - B).rank := by
  have he : A.map σ - B.map σ = (A - B).map σ := by
    ext i j
    simp
  rw [he]
  obtain ⟨r,c,h⟩ := Q484.Local.exists_rank_minor ((A-B).map σ)
  have hd : ((A-B).submatrix r c).det ≠ 0 := by
    intro hz
    apply h
    change (σ.mapMatrix ((A-B).submatrix r c)).det = 0
    rw [← σ.map_det, hz, map_zero]
  have hr := Matrix.rank_of_det_ne_zero hd
  rw [Fintype.card_fin] at hr
  exact hr.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

theorem discard_word_rank (σ : F →+* K) (Z V : Ξ → Matrix X X F)
    (digitsOf : T → ℤ → List Ξ) (u : T → ℕ → ℤ) (x : ℝ)
    (len rows unused : ℕ)
    (hr : ∀ w : List Ξ, ((w.map Z).prod - (w.map V).prod).rank ≤ w.length * rows)
    (hlen : ∀ t j, j ∈ waveIndices x → (digitsOf t (u t j)).length ≤ len)
    (budget : len * rows ≤ unused) :
    ∀ t j, j ∈ waveIndices x →
      (((digitsOf t (u t j)).map Z).prod.map σ -
       ((digitsOf t (u t j)).map V).prod.map σ).rank ≤ unused := by
  intro t j hj
  exact (mapped_difference_rank σ _ _).trans ((hr _).trans
    ((Nat.mul_le_mul_right rows (hlen t j hj)).trans budget))

private theorem discard_one_word (σ : F →+* K) (Z : Ξ → Matrix X X F)
    (V : Ξ → Matrix X X K) (bad : Ξ → Finset X) (w : List Ξ)
    (agree : ∀ q ∈ w, ∀ y ∉ bad q, ∀ z, σ (Z q y z) = V q y z) :
    ((w.map Z).prod.map σ - (w.map V).prod).rank ≤
      (w.map fun q => (bad q).card).sum := by
  induction w with
  | nil =>
    have h : (1 : Matrix X X F).map σ = 1 := by
      ext i j
      by_cases he : i = j <;> simp [Matrix.one_apply, he]
    simp [h]
  | cons q w ih =>
    have hq : ((Z q).map σ - V q).rank ≤ (bad q).card := by
      rw [← Matrix.rank_transpose]
      apply offBox_rank
      intro y hy z
      rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.map_apply]
      exact sub_eq_zero.mpr (agree q (by simp) y hy z)
    have hm : (Z q * (w.map Z).prod).map σ = (Z q).map σ * (w.map Z).prod.map σ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hm]
    have split (A B C D : Matrix X X K) : A * B - C * D =
        (A-C) * B + C * (B-D) := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [split]
    exact (rankSumBound _ _).trans (Nat.add_le_add
      ((Matrix.rank_mul_le_left _ _).trans hq)
      ((Matrix.rank_mul_le_right _ _).trans (ih fun a ha => agree a (List.mem_cons_of_mem _ ha))))

theorem discard_rank (σ : F →+* K) (Z : Ξ → Matrix X X F) (V : Ξ → Matrix X X K)
    (digitsOf : T → ℤ → List Ξ) (u : T → ℕ → ℤ) (x : ℝ) (unused : ℕ)
    (bad : Ξ → Finset X)
    (agree : ∀ t j, j ∈ waveIndices x → ∀ q ∈ digitsOf t (u t j),
      ∀ y ∉ bad q, ∀ z, σ (Z q y z) = V q y z)
    (budget : ∀ t j, j ∈ waveIndices x →
      ((digitsOf t (u t j)).map fun q => (bad q).card).sum ≤ unused) :
    ∀ t j, j ∈ waveIndices x →
      (((digitsOf t (u t j)).map Z).prod.map σ - ((digitsOf t (u t j)).map V).prod).rank ≤ unused :=
  fun t j hj => (discard_one_word σ Z V bad _ (agree t j hj)).trans (budget t j hj)

end Q484.General
