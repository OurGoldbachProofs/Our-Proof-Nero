import Q473Plus.Effect.Pullback
import Q473Plus.Effect.RightAction
namespace Q473Plus.Effect.Coleman
open Q473.Polar Matrix
open scoped Matrix
variable {R : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R] {P : ℕ}

noncomputable def shearAction (z : R) (s : PolarPrime P) :=
  reblock (polarT s.prime.ne_zero s.a s.c (skew z))

noncomputable def pullbackMatrix (z : R) (s : PolarPrime P) :=
  (actionMatrix (shearAction z s))ᴴ * actionMatrix (shearAction z s)

theorem isometry_of_pullback_matrix (L : Subring R) (tr : R →+ ℝ)
    (norm : ∀ u : R, ‖u‖^2 = tr (star u * u))
    (z : R) (s t : PolarPrime P)
    (F H : Matrix (Fin 4) (Fin 4) R) (fh : F*H = 1) (hf : H*F = 1)
    (f : ∀ i j, F i j ∈ L) (h : ∀ i j, H i j ∈ L)
    (polar : Fᴴ * pullbackMatrix z t * F = pullbackMatrix z s) :
    ∃ g : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
      (∀ x, g x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
      ∀ x, energy (shearAction z t (g x)) = energy (shearAction z s x) := by
  apply column_isometry L tr norm _ _ F H fh hf f h
  intro x
  have hu := square_pullback (actionMatrix (shearAction z s))
    (actionMatrix (shearAction z t)) F polar x
  rw [actionMatrix_apply (shearAction z t) (polar_right t z), actionMatrix_apply (shearAction z s) (polar_right s z)] at hu
  exact hu

end Q473Plus.Effect.Coleman

