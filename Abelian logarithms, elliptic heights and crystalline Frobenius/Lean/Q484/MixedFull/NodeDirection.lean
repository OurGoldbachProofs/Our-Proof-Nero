import Q484.MixedFull.NodePower
import Q484.MixedFull.JetFin
import Q484.MixedFull.GridLift
import Q484.Readout.NodeGridTarget

namespace Q484.Mixed
open Q484.Readout Q484.Stopping MvPolynomial Filter
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {n d k : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))

def actualNodeMatrix : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) L) :=
  (jetFin (targetLetter h)).map (MvPolynomial.map (algebraMap ℚ L))

def actualTangent : Matrix (Fin d) (Fin d) ℂ :=
  (periodDiagonal (2 * Real.pi * Complex.I) (scaledPeriod e t (2 * Real.pi * Complex.I))).submatrix
    (targetLetter h) (targetLetter h)

theorem actualNodeMatrix_eval (z : Fin n → ℂ) :
    (actualNodeMatrix L h).map (eval₂Hom (algebraMap L ℂ) z) =
      (jetMatrix z).submatrix (targetLetter h) (targetLetter h) := by
  rw [← jetFin_eval (targetLetter h) (algebraMap ℚ ℂ) z]
  ext i j
  exact eval₂_lift_rat L z _

theorem actualNodeMatrix_det (z : Fin n → ℂ) :
    ((actualNodeMatrix L h).map (eval₂Hom (algebraMap L ℂ) z)).det = 1 := by
  rw [actualNodeMatrix_eval, Matrix.det_submatrix_equiv_self, jetMatrix_det]

theorem shiftBasis_actual (z : Fin n → ℂ) :
    shiftBasisMatrix h e t (t.symm z) =
      (actualTangent h e t * (actualNodeMatrix L h).map (eval₂Hom (algebraMap L ℂ) z))ᵀ := by
  rw [actualNodeMatrix_eval, actualTangent, Matrix.submatrix_mul_equiv]
  ext i j
  exact nodeTargetEntry h e t z i j

theorem actualTangent_det : (actualTangent h e t).det ≠ 0 := by
  have he := (shiftBasisMatrix_unit h e t (t.symm 0)).ne_zero
  rw [shiftBasis_actual ℚ, Matrix.det_transpose, Matrix.det_mul, actualNodeMatrix_det, mul_one] at he
  exact he

variable {L}
theorem actualNodePower (tensor : (Fin k → Fin d) → MvPolynomial (Fin n) L)
    (gridPower : ℕ) :
    ∃ power : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x : Fin n → ℤ, (∀ a, (x a).natAbs ≤ m^gridPower) →
      let M := fun _ : Fin k => (actualTangent h e t * (actualNodeMatrix L h).map
        (eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
      ∃ W : Fin k → Matrix (Fin d) (Fin d) ℂ,
        (∀ i, W i * M i = 1) ∧
        (∀ j, ‖algebraMap L ℂ (eval (fun a => (x a : L)) (tensor j))‖ ≤ (m:ℝ)^power) ∧
        (∀ i a b, ‖M i a b‖ ≤ (m:ℝ)^power) ∧ (∀ i a b, ‖W i a b‖ ≤ (m:ℝ)^power) :=
  divisionNodePower tensor (actualNodeMatrix L h) (actualTangent h e t)
    (actualTangent_det h e t) (actualNodeMatrix_det L h) gridPower

end
end Q484.Mixed
