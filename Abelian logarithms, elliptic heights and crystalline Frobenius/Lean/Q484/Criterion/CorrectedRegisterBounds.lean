import Q484.Criterion.WholeOpBound
import Q484.Criterion.WholeSampleBound
import Q484.Criterion.ReceivingTail
namespace Q484.Criterion
open Q484.Smooth Q484.Readout Q484.Tensor MvPolynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem correctedRegisterBounds {F L I V : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [Algebra L ℂ] [Fintype I] [DecidableEq I]
    {H m N s bits U M T r d size : ℕ} (k : V → Fin size) (scale : F)
    (y : ℝ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F) (input : Matrix I (sliceEndpoint H m N s) F)
    (shift : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Fin (m*s) × Bool → ℤ → Matrix I I F)
    (height : WholeHeight bits U M T r w c out input)
    {A mass correction : ℝ} (ha : ∀ τ : F →ₐ[ℚ] ℂ, ‖τ scale‖ ≤ A)
    (hmass : 0 ≤ mass) (hcorrection : 0 ≤ correction)
    (hd : ∀ t j, j ∈ waveIndices y → ∀ i l, ((shift t (u t j) * (corr t (u t j)).map (C : F →+* MvPolynomial V F) : Matrix I I (MvPolynomial V F)) i l).totalDegree ≤ d)
    (hm : ∀ t j, j ∈ waveIndices y → ∀ (τ : F →ₐ[ℚ] ℂ) i l,
      ∑ e ∈ ((shift t (u t j) * (corr t (u t j)).map (C : F →+* MvPolynomial V F) : Matrix I I (MvPolynomial V F)) i l).support, ‖τ (((shift t (u t j) * (corr t (u t j)).map (C : F →+* MvPolynomial V F) : Matrix I I (MvPolynomial V F)) i l).coeff e)‖ ≤ mass)
    (hl : ∀ t j, j ∈ waveIndices y → ∀ (τ : F →ₐ[ℚ] ℂ) i l, ‖τ (lift t (u t j) i l)‖ ≤ correction) :
    let op : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F) := fun t z => shift t z * (corr t z).map C + (lift t z).map C
    let poly := fun t => (∑ j ∈ waveIndices y, (C (w t j) : MvPolynomial V F) •
      op t (u t j)) + (c t).map C
    let sample := scale • (sliceMatrix poly word (out.map C) (input.map C)).map
      (eval (fun i => ((k i).val : F)))
    let B := mass * (max 1 (size : ℝ)) ^ d + correction
    let cap := A * ((Fintype.card I : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits)^2 *
        (((waveIndices y).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * B) +
          (r : ℝ) * (1 + 2 / (2 : ℝ)^bits) *
            (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits))^(m*s))
    (∀ τ : F →ₐ[ℚ] ℂ, ¬ pairedProlongation L τ → ∀ i j, ‖τ (sample i j)‖ ≤ cap) ∧
      (∀ φ : F →ₐ[L] ℂ, ∀ i j, ‖φ (sample i j)‖ ≤ cap) := by
  intro op poly sample B cap
  have h (τ : F →ₐ[ℚ] ℂ) (i j) : ‖τ (sample i j)‖ ≤ cap := by
    have hx (a : V) : ‖τ.toRingHom ((k a).val : F)‖ ≤ max 1 (size : ℝ) := by
      rw [map_natCast, Complex.norm_natCast]
      exact (Nat.cast_le.mpr (k a).isLt.le).trans (le_max_right _ _)
    have hB : 0 ≤ B := by unfold B; positivity
    exact wholeSampleBound τ.toRingHom (fun a => ((k a).val : F)) scale y u w c out input op height
      (ha τ) hB (fun t a ha' b c' => by
        unfold op B
        rw [Matrix.add_apply, map_add, map_add, Matrix.map_apply, eval_C]
        exact (norm_add_le _ _).trans (add_le_add
          (wholeEvalBound τ.toRingHom _ _ (le_max_left _ _) hx (hd t a ha' b c')
            (hm t a ha' τ b c')) (hl t a ha' τ b c'))) i j
  exact ⟨fun τ _ => h τ, fun φ => h (φ.restrictScalars ℚ)⟩

end Q484.Criterion
