import Q484.Compression.Modes

/-! §2, lines 718–727. Matrix form of the common change of basis. -/

noncomputable section
namespace Q484.Compression

variable (I G : Type*) [AddCommGroup G] [Fintype I] [Fintype G]
  [DecidableEq I] [DecidableEq G] [DecidableEq (AddChar G ℂ)]

def blockFourierMatrix : Matrix (I × AddChar G ℂ) (I × G) ℂ :=
  LinearMap.toMatrix' (blockFourier I G).toLinearMap

def blockFourierInverse : Matrix (I × G) (I × AddChar G ℂ) ℂ :=
  LinearMap.toMatrix' (blockFourier I G).symm.toLinearMap

theorem blockFourierMatrix_mul_inverse :
    blockFourierMatrix I G * blockFourierInverse I G = 1 := by
  unfold blockFourierMatrix blockFourierInverse
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  exact (blockFourier I G).apply_symm_apply v

theorem blockFourierInverse_mul_matrix :
    blockFourierInverse I G * blockFourierMatrix I G = 1 := by
  unfold blockFourierMatrix blockFourierInverse
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  exact (blockFourier I G).symm_apply_apply v

theorem blockFourierMatrix_conjugate (δ : G) (c : ℂ) :
    (blockFourierMatrix I G * cyclicMatrix (I := I) δ c :
      Matrix (I × AddChar G ℂ) (I × G) ℂ) * blockFourierInverse I G =
      Matrix.diagonal (fun p : I × AddChar G ℂ => c * p.2 (-δ)) := by
  unfold blockFourierMatrix blockFourierInverse
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change blockFourier I G ((cyclicMatrix δ c).mulVec ((blockFourier I G).symm v)) =
    (Matrix.diagonal (fun p : I × AddChar G ℂ => c * p.2 (-δ))).mulVec v
  rw [blockFourier_conjugate]
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

end Q484.Compression
