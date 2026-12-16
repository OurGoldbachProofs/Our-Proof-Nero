import Q484.Height.Integrated
import Q484.Height.Nondegenerate
import Q484.Height.ResidualGrid

namespace Q484.Height
open Q484.Crystal Q484.Readout MvPolynomial

variable {I K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
  [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

/-- Finite comparison data to nondegeneracy on the actual kernel.
The index none is the chosen pivot. -/
theorem kernel_of_grids [Fintype I] [DecidableEq I]
    [Fintype (Col (Option I) (Sym2 (Option I)))]
    [DecidableEq (Col (Option I) (Sym2 (Option I)))]
    (f : (Option I → K) →ₗ[K] K)
    (B : LinearMap.BilinForm K (Option I → K))
    (t : Option I → K) (g h : Sym2 (Option I) → K)
    (i j : Sym2 (Option I) → Option I)
    (a b : F) (ha : a ≠ 0)
    (entries : ∀ x y, B (Pi.single x 1) (Pi.single y 1) = h s(x,y))
    (formula : ∀ z, algebraMap F K (a^2) * h z =
      g z - t (i z) * (algebraMap F K a * f (Pi.single (j z) 1)) -
      algebraMap F K b * (algebraMap F K a * f (Pi.single (i z) 1)) *
        (algebraMap F K a * f (Pi.single (j z) 1)))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (levels : HasMarkedGrids U (markedValues
      (fun k => algebraMap F K a * f (Pi.single k 1)) t g)) :
    (B.restrict (LinearMap.ker f)).Nondegenerate := by
  have hi := joint_of_grids (fun k => f (Pi.single k 1)) t g h i j a b ha formula U levels
  have hf : f (Pi.single none 1) ≠ 0 := by
    have ht : Transcendental F (f (Pi.single none 1)) := hi.transcendental (.inl none)
    intro hz
    rw [hz] at ht
    exact ht (show IsIntegral F (0 : K) from isIntegral_zero).isAlgebraic
  exact kernel_height_nondegenerate f B hf h entries hi

/-- Rank zero, with the zero-dimensional free space. -/
theorem empty_kernel [IsEmpty I] (f : (I → K) →ₗ[K] K)
    (B : LinearMap.BilinForm K (I → K)) :
    (B.restrict (LinearMap.ker f)).Nondegenerate := by
  constructor <;> intro x _ <;> exact Subsingleton.elim _ _

end Q484.Height

