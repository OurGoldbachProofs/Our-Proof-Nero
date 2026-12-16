import Q473Plus.Elliptic.Tower

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Matrix
variable {p : ℕ} [Fact p.Prime]

def matrix {F : Type*} [CommRing F] (x : Triple F) : Matrix (Fin 2) (Fin 2) F :=
  !![x.1, x.2.1; x.2.2, -x.1]

theorem matrix_comm {F : Type*} [CommRing F] (x y : Triple F) :
    matrix (comm x y) = matrix x * matrix y - matrix y * matrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,comm] <;> ring

theorem matrix_trace {F : Type*} [CommRing F] (x : Triple F) :
    (matrix x).trace = 0 := by simp [matrix, Matrix.trace,Fin.sum_univ_two]

theorem trace_range {F : Type*} [CommRing F] (A : Matrix (Fin 2) (Fin 2) F)
    (h : A.trace = 0) : matrix (A 0 0, A 0 1, A 1 0) = A := by
  have he : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace,Fin.sum_univ_two] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]
  exact (eq_neg_of_add_eq_zero_right he).symm

def act (L : Submodule ℤ_[p] (Triple ℚ_[p])) : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) :=
  Submodule.span ℤ_[p] {v | ∃ x ∈ L, ∃ w : Fin 2 → ℤ_[p],
    (matrix x).mulVec (integralInclusion w) = v}

theorem act_scale (L : Submodule ℤ_[p] (Triple ℚ_[p])) (c : ℚ_[p]) :
    act (L.map (scale ℤ_[p] c)) = (act L).map (dilate c) := by
  have eq (x : Triple ℚ_[p]) : matrix (scale ℤ_[p] c x) = c • matrix x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scale,matrix]
  unfold act
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℤ_[p])
  ext v
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,w,rfl⟩
    refine ⟨_,⟨x,hx,w,rfl⟩,?_⟩
    rw [eq,Matrix.smul_mulVec]
    rfl
  · rintro ⟨_,⟨x,hx,w,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,w,?_⟩
    rw [eq,Matrix.smul_mulVec]
    rfl

end Q473Plus.Elliptic
