import Q484.HeightGrid.JetTransport
import Q484.Criterion.JetCoefficients

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section
variable {I J K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

def coefficients (F : Type) [Field F] [CharZero F] (w : Fin (2*r) → Col I J) :
    MvPolynomial (MarkParam I J) F :=
  MvPolynomial.map (algebraMap ℚ F)
    (markedJet row col (2*r) (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f) w)

theorem coefficients_true (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0) :
    (fun w => eval z (MvPolynomial.map σ.toRingHom (coefficients row col r f a F w))) =
      pureCoordinates (2*r) (direction I J K) := by
  have hz : aeval z (rename Sum.inl f) = 0 := by rw [aeval_rename]; exact hf
  rw [← markedJet_true row col (2*r) (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ))
    (rename Sum.inl f) z hz]
  have he : σ.toRingHom.comp (algebraMap ℚ F) = algebraMap ℚ K := by
    exact RingHom.ext fun x => σ.commutes x
  funext w
  rw [coefficients, map_map, he, ← eval₂_eq_eval_map, aeval_def]

theorem coefficients_complex (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    {L : ℕ} (x : MarkParam I J → Fin L) :
    tensorAction (2*r) (samplePeriodMatrix I J U * shearMatrix row col (fullPoint a (some x)))
      (fun w => σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w))) =
      gridTensor row col r U f a (some x) := by
  have he : σ.comp (aeval (fun i => gridNode F (x i))) = aeval (fullPoint a (some x)) := by
    ext i
    simp [fullPoint, gridPoint, gridNode]
  have h (w : Fin (2*r) → Col I J) :
      σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w)) =
      aeval (fullPoint a (some x)) (markedJet row col (2*r)
        (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f) w) := by
    rw [coefficients, ← eval₂_eq_eval_map, ← aeval_def]
    exact DFunLike.congr_fun he _
  rw [funext h]
  rfl

end
end Q484.HeightGrid

