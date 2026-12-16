import Q484.Readout.JetSample
import Q484.OneEquation.SampleCut

namespace Q484.Mixed
open Q484.Readout Q484.Main Q484.OneEquation MvPolynomial Matrix
noncomputable section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] {d : ℕ}

def negativeJetEntry (x y : Letter ι) : MvPolynomial ι ℚ :=
  match x with
  | .inr (.inl i) => C ((Pi.single y 1 : Letter ι → ℚ) (.inr (.inl i))) +
      C ((Pi.single y 1 : Letter ι → ℚ) (.inl ())) * (-X i)
  | z => C ((Pi.single y 1 : Letter ι → ℚ) z)

def jetFin (e : Fin d ≃ Letter ι) : Matrix (Fin d) (Fin d) (MvPolynomial ι ℚ) :=
  (Matrix.of (negativeJetEntry (ι := ι))).submatrix e e

theorem jetFin_eval (e : Fin d ≃ Letter ι) (σ : ℚ →+* K) (z : ι → K) :
    (jetFin e).map (eval₂Hom σ z) = (jetMatrix z).submatrix e e := by
  ext a b
  change eval₂Hom σ z (negativeJetEntry (e a) (e b)) = jetMatrix z (e a) (e b)
  rw [jetMatrix, LinearMap.toMatrix'_apply]
  generalize e a = x
  generalize e b = y
  rcases x with (_ | i | ij)
  · change _ = (Pi.single y 1 : Letter ι → K) (.inl ())
    simp only [negativeJetEntry, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : Letter ι → K) (.inr (.inl i)) +
      (Pi.single y 1 : Letter ι → K) (.inl ()) * (-z i)
    simp only [negativeJetEntry, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : Letter ι → K) (.inr (.inr ij))
    simp only [negativeJetEntry, Pi.single_apply]
    split_ifs <;> simp

theorem jetFin_det (e : Fin d ≃ Letter ι) (σ : ℚ →+* K) (z : ι → K) :
    ((jetFin e).map (eval₂Hom σ z)).det = 1 := by
  rw [jetFin_eval, Matrix.det_submatrix_equiv_self e, jetMatrix_det]

private theorem jetFin_mul (e : Fin d ≃ Letter ι)
    (M : Matrix (Letter ι) (Letter ι) ℂ) (x : Letter ι → ℂ) :
    (M.submatrix e e).mulVec (x ∘ e) = M.mulVec x ∘ e := by
  funext i
  exact Fintype.sum_equiv e (fun j => M (e i) (e j) * x (e j))
    (fun j => M (e i) j * x j) (fun _ => rfl)

theorem jetFin_direction (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (z : ι → ℂ) :
    direction (jetFin e) (jetDirection ι ℚ ∘ e) (algebraMap ℚ ℂ)
      ((periodDiagonal τ U).submatrix e e) z = periodVector τ U z ∘ e := by
  have h : algebraMap ℚ ℂ ∘ (jetDirection ι ℚ ∘ e) = jetDirection ι ℂ ∘ e := by
    funext i
    simp only [Function.comp_apply]
    generalize e i = x
    rcases x with (_ | i | ij)
    · exact map_one (algebraMap ℚ ℂ)
    · exact map_zero (algebraMap ℚ ℂ)
    · change algebraMap ℚ ℂ ((1 : Matrix ι ι ℚ) ij.1 ij.2) = (1 : Matrix ι ι ℂ) ij.1 ij.2
      simp only [Matrix.one_apply]
      split <;> simp
  rw [direction, jetFin_eval, h, jetFin_mul, jetFin_mul, jetDirection_image]

end
end Q484.Mixed
