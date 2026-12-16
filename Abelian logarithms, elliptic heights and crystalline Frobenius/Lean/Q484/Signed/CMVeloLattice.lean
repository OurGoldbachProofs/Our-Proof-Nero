import Q484.Curve.StackedRationalPoints
import Q484.Signed.RegulatorCoordinates
import Q484.Rank.TensorLog

namespace Q484.Signed
open Q484.Rank Q484.Curve Matrix Module
open scoped TensorProduct

variable {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype ι] [DecidableEq ι]

theorem cm_velo_lattice (f : G →+ H) (g : H →+ G) (d : ℕ) (hd : 0 < d)
    (h : ∀ x, g (f x) = d • x) (k : ∀ y, f (g y) = d • y)
    (b : Basis ι ℚ (ℚ ⊗[ℤ] G)) (b' : Basis ι ℚ (ℚ ⊗[ℤ] H)) :
    ∃ U : Matrix ι ι ℚ, U.det ≠ 0 ∧
      ∀ j, (f.toIntLinearMap.baseChange ℚ) (b j) = ∑ i, U i j • b' i := by
  obtain ⟨U,V,e,_,a⟩ := regulator_basis_change b' (b.map (stackedPointEquiv f g d hd h k))
  refine ⟨U,?_,fun j => ?_⟩
  · have he := congrArg Matrix.det e
    rw [Matrix.det_mul,Matrix.det_one] at he
    exact left_ne_zero_of_mul (he.trans_ne one_ne_zero)
  · have aj := a j
    rw [Basis.map_apply] at aj
    exact aj

theorem cm_velo_points (f : G →+ H) (g : H →+ G) (d : ℕ) (hd : 0 < d)
    (h : ∀ x, g (f x) = d • x) (k : ∀ y, f (g y) = d • y)
    (P : ι → G) (Q : ι → H)
    (b : Basis ι ℚ (ℚ ⊗[ℤ] G)) (b' : Basis ι ℚ (ℚ ⊗[ℤ] H))
    (hb : ∀ i, b i = rationalTensor G (P i)) (hb' : ∀ i, b' i = rationalTensor H (Q i)) :
    ∃ U : Matrix ι ι ℚ, U.det ≠ 0 ∧
      ∀ j, rationalTensor H (f (P j)) = ∑ i, U i j • rationalTensor H (Q i) := by
  obtain ⟨U,hu,e⟩ := cm_velo_lattice f g d hd h k b b'
  refine ⟨U,hu,fun j => ?_⟩
  have ej := e j
  simp only [hb,hb'] at ej
  exact ej

theorem cm_velo_matrix {K : Type*} [Field K] [CharZero K] (B : H →+ H →+ K)
    (P Q : ι → H) (U : Matrix ι ι ℚ)
    (e : ∀ j, rationalTensor H (P j) = ∑ i, U i j • rationalTensor H (Q i)) :
    Matrix.of (fun i j => B (P i) (P j)) =
      (U.map (algebraMap ℚ K))ᵀ * Matrix.of (fun i j => B (Q i) (Q j)) *
        U.map (algebraMap ℚ K) := by
  have ev (L : H →+ K) (j : ι) :
      L (P j) = ∑ i, algebraMap ℚ K (U i j) * L (Q i) := by
    have h := congrArg (rationalLift L) (e j)
    simpa only [rationalLift_apply,map_sum,map_smul,Algebra.smul_def] using h
  let left (y : H) : H →+ K :=
    { toFun := fun x => B x y
      map_zero' := by simp
      map_add' := by intro x z; simp }
  ext i j
  simp only [of_apply,Matrix.mul_apply,transpose_apply,Matrix.map_apply,Finset.sum_mul]
  change left (P j) (P i) = _
  rw [ev,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  change algebraMap ℚ K (U a i) * B (Q a) (P j) = _
  rw [ev,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

end Q484.Signed
