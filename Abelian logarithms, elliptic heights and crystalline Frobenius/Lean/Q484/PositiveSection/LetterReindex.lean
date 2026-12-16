import Q484.MovingCompare.WordSize

namespace Q484.PositiveSection
open Q484.MovingCompare Matrix

variable {K X Y S : Type} [Field K] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]

theorem letterReindexMul (e : Y ≃ X) (A B : Matrix X X K) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e (fun t => A (e i) t * B t (e j))).symm

theorem letterReindexRank (e : Y ≃ X) (U : Matrix X X K) :
    (1 - U.submatrix e e).rank = (1 - U).rank := by
  have h : 1 - U.submatrix e e = (1 - U).submatrix e e := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [h]
  refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  have hr := Matrix.rank_submatrix_le ((1 - U).submatrix e e) e.symm e.symm
  have hi : ((1 - U).submatrix e e).submatrix e.symm e.symm = 1 - U := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [hi] at hr
  exact hr

theorem letterReindexWords [NumberField K] (e : Y ≃ X)
    (U : Matrix X X K) (raw : S → Matrix X X K)
    {k : ℕ} {R c W : ℝ}
    (hrank : ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card X : ℝ) * (2*c))
    (hwords : ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x (fun i => raw i * U) digits W ((2:ℝ)^W))) :
    ((1 - U.submatrix e e).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2*c) ∧
    ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List S),
      (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
      Nonempty (WordSize (n := n) (l := l) x
        (fun i => (raw i).submatrix e e * U.submatrix e e) digits W ((2:ℝ)^W)) := by
  refine ⟨by rw [letterReindexRank, Fintype.card_congr e]; exact hrank, ?_⟩
  intro n l x digits hlen
  obtain ⟨w⟩ := hwords (n := n) (l := l) x digits hlen
  simp_rw [← letterReindexMul]
  refine ⟨⟨w.J,w.hJ,w.length,w.size,w.hsize,w.hlen,?_,?_,?_,w.hJlog⟩⟩
  · exact fun a j hj z hz i t => w.hden a j hj z hz (e i) (e t)
  · exact fun a j hj z hz σ i t => w.hall a j hj z hz σ (e i) (e t)
  · rw [Fintype.card_congr e]
    exact w.hB

end Q484.PositiveSection
