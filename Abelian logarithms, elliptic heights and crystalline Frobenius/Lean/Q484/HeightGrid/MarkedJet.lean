import Q484.HeightGrid.Shear
import Q484.HeightGrid.SamplesCols
import Q484.Readout.JetBridge

namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Matrix MvPolynomial
noncomputable section
variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype J] [DecidableEq J]
variable (row col : J → I)

def shearPoly := shearMatrix row col (X : MarkParam I J → MvPolynomial (MarkParam I J) ℚ)

theorem shearPoly_eval (z : MarkParam I J → K) :
    (shearPoly row col).map (aeval z) = shearMatrix row col z := by
  ext i j
  simp only [Matrix.map_apply, shearPoly, shearMatrix, LinearMap.toMatrix'_apply]
  have hs (k : Col I J) :
      aeval z ((Pi.single j 1 : Col I J → MvPolynomial (MarkParam I J) ℚ) k) =
        (Pi.single j 1 : Col I J → K) k := by
    simp only [Pi.single_apply]
    split_ifs <;> simp
  change aeval z (cross row col X Finset.univ (Pi.single j 1) i +
    shift X i * (Pi.single j 1 : Col I J → MvPolynomial (MarkParam I J) ℚ) .scalar) =
    cross row col z Finset.univ (Pi.single j 1) i +
      shift z i * (Pi.single j 1 : Col I J → K) .scalar
  cases i <;> simp only [cross, shift, Finset.mem_univ, if_true, map_add, map_mul,
    map_neg, map_zero, aeval_X, hs]

def direction (I J K : Type) [Field K] : Col I J → K :=
  rawFrame 1 1 0

theorem direction_cast :
    (fun j => (direction I J ℚ j : K)) = direction I J K := by
  funext i
  cases i <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite]

def markedJet (k : ℕ) (a : MarkParam I J → ℚ) (f : MvPolynomial (MarkParam I J) ℚ)
    (w : Fin k → Col I J) : MvPolynomial (MarkParam I J) ℚ :=
  (∏ i, C (direction I J ℚ (w i))) - (f * C ((aeval a f)⁻¹)) *
    ∏ i, ((shearPoly row col).adjugate *ᵥ
      (fun j => C ((shearMatrix row col a *ᵥ direction I J ℚ) j))) (w i)

private theorem cast_eval (a : MarkParam I J → ℚ) (f : MvPolynomial (MarkParam I J) ℚ) :
    algebraMap ℚ K (aeval a f) = aeval (fun i => (a i : K)) f := by
  have h : (Algebra.ofId ℚ K).comp (aeval a) = aeval (fun i => (a i : K)) := by
    ext i
    simp
  exact DFunLike.congr_fun h f

theorem markedJet_eval (k : ℕ) (a : MarkParam I J → ℚ)
    (f : MvPolynomial (MarkParam I J) ℚ) (z : MarkParam I J → K) :
    (fun w => aeval z (markedJet row col k a f w)) =
      polyH k (pureCoordinates k) (shearMatrix row col z)
        (shearMatrix row col (fun i => (a i : K))) (direction I J K)
        (aeval z f) (aeval (fun i => (a i : K)) f) := by
  have hadj : (shearPoly row col).adjugate.map (aeval z) = (shearMatrix row col z).adjugate := by
    exact ((aeval z : MvPolynomial (MarkParam I J) ℚ →ₐ[ℚ] K).map_adjugate
      (shearPoly row col)).trans (congrArg Matrix.adjugate (shearPoly_eval row col z))
  have ha : (shearMatrix row col a).map (algebraMap ℚ K) =
      shearMatrix row col (fun i => (a i : K)) := by
    rw [← shearPoly_eval row col a, ← shearPoly_eval row col (fun i => (a i : K))]
    ext i j
    simp only [Matrix.map_apply, cast_eval]
  have he : direction I J K = (fun j => algebraMap ℚ K (direction I J ℚ j)) := by
    simpa using (direction_cast (I := I) (J := J) (K := K)).symm
  funext w
  unfold markedJet polyH
  rw [shear_det, one_pow, one_smul, ← hadj, ← ha, he]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pureCoordinates, map_sub,
    map_prod, map_mul, aeval_C, map_inv₀, cast_eval, div_eq_mul_inv,
    Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]

theorem markedJet_true (k : ℕ) (a : MarkParam I J → ℚ)
    (f : MvPolynomial (MarkParam I J) ℚ) (z : MarkParam I J → K)
    (hf : aeval z f = 0) :
    (fun w => aeval z (markedJet row col k a f w)) =
      pureCoordinates k (direction I J K) := by
  rw [markedJet_eval]
  exact polyH_true _ _ _ _ _ _ _ (shear_det row col z) hf

theorem markedJet_complex (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (a : MarkParam I J → ℚ) (f : MvPolynomial (MarkParam I J) ℚ) (z : MarkParam I J → ℂ) :
    tensorAction (2*r) (samplePeriodMatrix I J U * shearMatrix row col z)
      (fun w => aeval z (markedJet row col (2*r) a f w)) =
      markedSample r U (projectMarks z) - (aeval z f / aeval (fun i => (a i : ℂ)) f) •
        markedSample r U (projectMarks (fun i => (a i : ℂ))) := by
  rw [markedJet_eval]
  have h := polyH_transformed (2*r) (pureCoordinates (2*r)) (samplePeriodMatrix I J U)
    (shearMatrix row col z) (shearMatrix row col (fun i => (a i : ℂ)))
    (direction I J ℂ) (aeval z f) (aeval (fun i => (a i : ℂ)) f)
    (tensorAction (2*r) (samplePeriodMatrix I J U * shearMatrix row col z)).toLinearMap
    (pureCoordinates_smul (2*r)) (tensorAction_mul_pure (2*r) _ _)
  rw [shear_det, one_pow, one_smul, direction, shear_direction, shear_direction,
    samplePeriodMatrix_rawFrame, samplePeriodMatrix_rawFrame] at h
  exact h

end
end Q484.HeightGrid

