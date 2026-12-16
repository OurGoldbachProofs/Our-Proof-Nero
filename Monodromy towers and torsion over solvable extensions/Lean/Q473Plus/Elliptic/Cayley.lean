import Q473Plus.Elliptic.Action

namespace Q473Plus.Elliptic.Theta
open Matrix
variable {R : Type*} [CommRing R]

def scalarPlus (a : R) (x : Triple R) : Matrix (Fin 2) (Fin 2) R :=
  a • (1 : Matrix (Fin 2) (Fin 2) R) + matrix x

def normForm (x : Triple R) := x.1^2 + x.2.1*x.2.2

theorem square (x : Triple R) :
    matrix x * matrix x = normForm x • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix,normForm] <;> ring

theorem cayley (c : R) (x : Triple R) (h : normForm x = c*(1+c)) :
    (scalarPlus (1+2*c) ((2 : R) • x) - 1) * scalarPlus (1+c) (-x) =
      matrix ((2 : R) • x) := by
  unfold normForm at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarPlus,matrix,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -2 * h

theorem product (c : R) (x : Triple R) (h : normForm x = c*(1+c)) :
    scalarPlus (1+c) (-x) * scalarPlus (1+c) x =
      (1+c) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  unfold normForm at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarPlus,matrix,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -h

def correction (c : R) (x : Triple R) (h : normForm x = c*(1+c)) (u : Rˣ)
    (hu : (u : R) = 1+c) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  let A := scalarPlus (1+c) (-x)
  let B := (↑(u⁻¹) : R) • scalarPlus (1+c) x
  have ab : A * B = 1 := by
    unfold A B
    rw [mul_smul_comm,product c x h,← hu,← mul_smul,Units.inv_mul,one_smul]
  have ba : B * A = 1 := mul_eq_one_comm.mp ab
  { toLinearMap := Matrix.toLin' A
    invFun := Matrix.toLin' B
    left_inv := by
      intro v
      change Matrix.toLin' B (Matrix.toLin' A v) = v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,ba,Matrix.one_mulVec]
    right_inv := by
      intro v
      change Matrix.toLin' A (Matrix.toLin' B v) = v
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,ab,Matrix.one_mulVec] }

theorem correction_apply (c : R) (x : Triple R) (h : normForm x = c*(1+c)) (u : Rˣ)
    (hu : (u : R) = 1+c) (w : Fin 2 → R) :
    (matrix ((2 : R) • x)).mulVec w =
      (scalarPlus (1+2*c) ((2 : R) • x)).mulVec (correction c x h u hu w) -
        correction c x h u hu w := by
  change _ = _ - (scalarPlus (1+c) (-x)).mulVec w
  rw [← cayley c x h,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  rfl

end Q473Plus.Elliptic.Theta
