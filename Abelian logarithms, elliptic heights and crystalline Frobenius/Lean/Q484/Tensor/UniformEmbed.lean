import Q484.Tensor.PadMatrix

namespace Q484.Tensor
open Q484.Compression
noncomputable section

variable {S T X : Type*} [Fintype S] [DecidableEq T]

def embedRows (e : S ↪ T) (i : Matrix S X ℂ) : Matrix T X ℂ := padRight e i
def embedCols (e : S ↪ T) (p : Matrix X S ℂ) : Matrix X T ℂ := padLeft e p

theorem embedRows_le (e : S ↪ T) (i : Matrix S X ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hi : ∀ a b, ‖i a b‖ ≤ B) (a : T) (b : X) :
    ‖embedRows e i a b‖ ≤ B := padRight_le e i hB hi a b

theorem embedCols_le (e : S ↪ T) (p : Matrix X S ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hp : ∀ a b, ‖p a b‖ ≤ B) (a : X) (b : T) :
    ‖embedCols e p a b‖ ≤ B := padLeft_le e p hB hp a b

theorem embed_mul [Fintype T] (e : S ↪ T) (i : Matrix S X ℂ) (p : Matrix X S ℂ) :
    embedCols e p * embedRows e i = p * i := by
  classical
  unfold embedCols embedRows padLeft padRight
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inclusion e).transpose, retract_inclusion,
    Matrix.one_mul]

theorem embed_sandwich [Fintype X] (e : S ↪ T) (i : Matrix S X ℂ) (p : Matrix X S ℂ)
    (M : Matrix X X ℂ) :
    embedRows e i * M * embedCols e p = padMatrix e (i * M * p) := by
  simp only [embedRows, embedCols, padLeft, padRight, padMatrix, Matrix.mul_assoc]

theorem embed_submatrix (e : S ↪ T) (M : Matrix S S ℂ) :
    (padMatrix e M).submatrix e e = M := by
  classical
  ext a b
  simp [padMatrix, Matrix.mul_apply, inclusion, Function.swap, e.injective.eq_iff]

theorem embed_zero_row (e : S ↪ T) (M : Matrix S S ℂ) (y : T) (hy : y ∉ Set.range e)
    (z : T) : padMatrix e M y z = 0 := by
  have h : ∀ a, y ≠ e a := fun a ha => hy ⟨a,ha.symm⟩
  simp [padMatrix, Matrix.mul_apply, inclusion, h]

theorem embed_zero_col (e : S ↪ T) (M : Matrix S S ℂ) (y : T) (hy : y ∉ Set.range e)
    (z : T) : padMatrix e M z y = 0 := by
  have h : ∀ a, y ≠ e a := fun a ha => hy ⟨a,ha.symm⟩
  simp [padMatrix, Matrix.mul_apply, inclusion, Function.swap, h]

end
end Q484.Tensor
