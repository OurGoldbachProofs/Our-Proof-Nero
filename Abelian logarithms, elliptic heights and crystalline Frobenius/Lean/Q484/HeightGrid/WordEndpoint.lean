import Q484.HeightGrid.CorrectedSite
import Q484.HeightGrid.InverseBound
import Q484.Criterion.EntryLabels
import Q484.Tensor.EntryRelabel
import Q484.Spectral.Sites

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section

theorem stream_positions (s d t : ℕ) (u : ∀ i, siteBasis s d t i) (i : Fin t) :
    let z := (streamEntries s d t).symm ((groupLegs s d t).symm u)
    (z.1 i 1, z.2 i 0) = u (.inl 0) i ∧ (z.1 i 2, z.2 i 1) = u (.inl 1) i ∧
      z.1 i 0 = fun a => u (.inr a) i := ⟨rfl,rfl,rfl⟩

variable {I J F State End : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)] [Field F] [CharZero F] [Fintype State]
  (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
  (U : Matrix (Fin 2) (Fin 2) ℂ)
  (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
  (hτ : U.det ≠ 0) {L : ℕ} (x : MarkParam I J → Fin L)
  (left : Word I J r → Matrix End State ℂ) (y : MarkPower I J r)

def wordEndpoint : Matrix End State ℂ :=
  ∑ w, tensorAction (2*r)
    (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹) y w • left w

theorem wordEndpoint_apply (σ : F →ₐ[ℚ] ℂ) (P : Word I J r → MvPolynomial (MarkParam I J) F)
    (M : Matrix State State ℂ) (R : Matrix State End ℂ) (i j : End)
    (raw : ∀ w, (left w * M * R) i j = σ (eval (fun l => gridNode F (x l)) (P w))) :
    (wordEndpoint row col r a U n hn Ω hτ x left y * M * R) i j =
      correctedSite row col r a σ U n hn Ω hτ x P y := by
  rw [wordEndpoint, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_apply, correctedSite]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, raw w, mul_comm]

set_option maxHeartbeats 1200000 in
theorem wordEndpoint_range (hU : ∀ v : ℂ × ℂ, Matrix.mulVec U (periodPair v) =
      periodPair (U.det • Ω.symm v)) (f : MvPolynomial (MarkIndex I J) ℚ)
    (frame radius : ℝ) (frame₀ : 0 ≤ frame)
    (frame₁ : ∀ i j, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate i k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k j‖ ≤ frame)
    (near : ‖gridTensor row col r U f a (some x) - y‖ ≤ radius)
    (digits : ℕ) (B : ℝ) (i : End) (j : State)
    (bound :
      let mass := ((Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) *
        (‖gridTensor row col r U f a (some x)‖ + radius)) * ∑ w, ‖left w i j‖
      mass + 2 / (2 : ℝ)^digits ≤ B ∧ mass ≤ 2^digits) :
    EntryRange digits B (wordEndpoint row col r a U n hn Ω hτ x left y i j) := by
  have hy : ‖y‖ ≤ ‖gridTensor row col r U f a (some x)‖ + radius := by
    exact (norm_le_norm_add_norm_sub (gridTensor row col r U f a (some x)) y).trans
      (add_le_add le_rfl near)
  let T := tensorAction (2*r)
    (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)
  have hT : ‖T‖ ≤ (Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) :=
    inverse_node_bound row col n hn Ω U hτ hU r L a x frame frame₀ frame₁
  have h : ‖wordEndpoint row col r a U n hn Ω hτ x left y i j‖ ≤
      ((Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) *
        (‖gridTensor row col r U f a (some x)‖ + radius)) * ∑ w, ‖left w i j‖ := by
    rw [wordEndpoint, Matrix.sum_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro w _
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (T y) w).trans
      ((T.le_opNorm y).trans (mul_le_mul hT hy (norm_nonneg _) (by positivity)))) (norm_nonneg _)
  exact ⟨(add_le_add h le_rfl).trans bound.1,h.trans bound.2⟩

end
end Q484.HeightGrid
