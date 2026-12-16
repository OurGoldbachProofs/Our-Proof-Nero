import Q484.HeightGrid.Coefficients
import Q484.HeightGrid.SamplesMatrix

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J K F : Type} [NormedField K] [CharZero K] [Field F] [CharZero F]
variable [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

abbrev Word (I J : Type) (r : ℕ) := Fin (2*r) → Col I J

def contract (A : Word I J r → MvPolynomial (MarkParam I J) F) :=
  ∑ w, A w * coefficients row col r f a F w

theorem direction_norm (w : Word I J r) :
    ‖pureCoordinates (2*r) (direction I J K) w‖ ≤ 1 := by
  unfold pureCoordinates
  have h (i : Fin (2*r)) : ‖direction I J K (w i)‖ ≤ 1 := by
    cases w i <;> simp [direction, rawFrame, Matrix.one_apply] <;> split <;> simp
  generalize (Finset.univ : Finset (Fin (2*r))) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans ih

theorem contract_true (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0)
    (A : Word I J r → MvPolynomial (MarkParam I J) F) :
    eval z (MvPolynomial.map σ.toRingHom (contract row col r f a A)) =
      ∑ w, eval z (MvPolynomial.map σ.toRingHom (A w)) *
        pureCoordinates (2*r) (direction I J K) w := by
  unfold contract
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [map_mul, map_mul, congrFun (coefficients_true row col r f a σ z hf) w]

theorem contract_error (σ : F →ₐ[ℚ] K) (z : MarkParam I J → K)
    (hf : aeval (projectMarks z) f = 0)
    (A : Word I J r → MvPolynomial (MarkParam I J) F) (original : Word I J r → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {δ : ℝ} (hd : 0 ≤ δ)
    (herr : ∀ w, ‖original w - eval z (MvPolynomial.map σ.toRingHom (A w))‖ ≤ δ) :
    ‖(∑ w, original w * pureCoordinates (2*r) (direction I J K) w) -
      eval z (MvPolynomial.map σ.toRingHom (contract row col r f a A))‖ ≤ δ := by
  rw [contract_true row col r f a σ z hf, ← Finset.sum_sub_distrib]
  generalize (Finset.univ : Finset (Word I J r)) = s
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert w s hw ih =>
    rw [Finset.sum_insert hw, ← sub_mul]
    apply (ultra _ _).trans
    refine max_le ?_ ih
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (direction_norm r w)).trans (herr w)

theorem actual_complex (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    {L : ℕ} (x : MarkParam I J → Fin L) :
    tensorAction (2*r) (U.det • markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)
      (fun w => σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w))) =
      markedSample r U (projectMarks (fullPoint a (some x))) -
        (aeval (projectMarks (fullPoint a (some x))) f / aeval (fun j => (a j : ℂ)) f) •
        markedSample r U (fun j => (a j : ℂ)) := by
  rw [markedIncrementMatrix_eq row col _ n hn Ω U hτ hU,
    coefficients_complex row col r f a σ U x, gridTensor_eq]

end
end Q484.HeightGrid
