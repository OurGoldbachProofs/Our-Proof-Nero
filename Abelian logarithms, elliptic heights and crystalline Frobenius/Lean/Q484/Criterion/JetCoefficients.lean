import Q484.Criterion.SelectedJets
import Q484.Readout.JetBridge

namespace Q484.Criterion
open MvPolynomial Q484.Readout Q484.Main
variable {ι F K : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [CharZero F] [Field K] [CharZero K]

def gridNode (F : Type) [Field F] {L : ℕ} (j : Fin L) : F :=
  (j.val : F)

theorem gridNode_injective (σ : F →+* K) (L : ℕ) :
    Function.Injective (fun j : Fin L => σ (gridNode F j)) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast (σ.injective h : (i.val : F) = (j.val : F))

noncomputable def jetCoefficients (F : Type) [Field F] [CharZero F] (k : ℕ)
    (a : ι → ℤ) (f : MvPolynomial ι ℚ) (w : Fin k → Letter ι) : MvPolynomial ι F :=
  MvPolynomial.map (algebraMap ℚ F) (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w)

/-- The polynomial replacement evaluated in any completion over the chosen
field specializes to the original direction at the true logarithm. -/
theorem jetCoefficients_true (σ : F →ₐ[ℚ] K) (k : ℕ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (z : ι → K) (hf : aeval z f = 0) :
    (fun w => eval z (MvPolynomial.map σ.toRingHom (jetCoefficients F k a f w))) =
      pureCoordinates k (jetDirection ι K) := by
  rw [← jetTensor_true k a f z hf]
  have he : σ.toRingHom.comp (algebraMap ℚ F) = algebraMap ℚ K := by
    exact RingHom.ext fun x => σ.commutes x
  funext w
  rw [jetCoefficients, map_map, he, ← eval₂_eq_eval_map, aeval_def]

/-- At every complex embedding the very same polynomial gives the
ordered grid jet used in the stopped trace test. -/
theorem jetCoefficients_grid (σ : F →ₐ[ℚ] ℂ) (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ)
    (a : ι → ℤ) (f : MvPolynomial ι ℚ) {L : ℕ} (x : ι → Fin L) :
    tensorAction k (periodDiagonal τ U * jetMatrix (gridPoint a (some x)))
      (fun w => σ (eval (fun i => gridNode F (x i)) (jetCoefficients F k a f w))) =
      gridJet k τ U f a (some x) := by
  have he : σ.comp (aeval (fun i => gridNode F (x i))) = aeval (gridPoint a (some x)) := by
    ext i
    simp [gridPoint, gridNode]
  have h (w : Fin k → Letter ι) :
      σ (eval (fun i => gridNode F (x i)) (jetCoefficients F k a f w)) =
      aeval (gridPoint a (some x)) (jetTensor k (fun i => (a i : ℚ)) (jetDirection ι ℚ) f w) := by
    rw [jetCoefficients, ← eval₂_eq_eval_map, ← aeval_def]
    exact DFunLike.congr_fun he _
  rw [funext h, jetTensor_evaluate]
  rfl

end Q484.Criterion

