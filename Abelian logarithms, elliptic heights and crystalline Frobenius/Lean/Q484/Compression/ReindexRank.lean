import Q484.Compression.Assembly

namespace Q484.Compression
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] (e : Z ≃ Y) (i : Matrix Y X ℂ) (p : Matrix X Y ℂ)

theorem reindex_retraction (h : p * i = 1) :
    p.submatrix id e * i.submatrix e id = 1 := by
  ext a b
  calc
    _ = (p * i) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact e.sum_comp (fun z => p a z * i z b)
    _ = _ := by rw [h]

theorem reindex_transport_rank (B : Matrix X X ℂ) (D : Matrix Y Y ℂ) :
    (i.submatrix e id * B * p.submatrix id e - D.submatrix e e).rank ≤
      (i * B * p - D).rank := by
  have he : i.submatrix e id * B * p.submatrix id e - D.submatrix e e =
      (i * B * p - D).submatrix e e := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

end Q484.Compression
