import Q484.HeightFull.ReceiveChart
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J F : Type} [Field F] [CharZero F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
  (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
  {L : ℕ} (x : MarkParam I J → Fin L)


set_option maxHeartbeats 1500000 in
include hU in
theorem chartWords_site_error {V : Type} (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (M : Word I J r → ℂ) (y : MarkPower I J r) (model : ℂ)
    {radius δ ε tolerance : ℝ}
    (near : ‖gridTensor row col r U f a (some x) - y‖ ≤ radius)
    (hd : ‖σ (eval (fun i => gridNode F (x i)) (rename u D)) -
      ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ)
    (ht : ∑ w, ‖M w - σ (eval (fun i => gridNode F (x i)) (T w))‖ ≤ ε)
    (hm : ‖correctedSite row col r a σ U n hn Ω hτ x T y - model‖ ≤ tolerance) :
    let φ := σ.toRingHom.comp (eval (fun i => gridNode F (x i)))
    let op := tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)
    ‖φ (contract row col r f a (chartWords r u D T)) - model‖ ≤
      (‖φ (rename u D)‖ + 2 * ∑ w, ‖φ (T w)‖) * (‖op‖ * radius) +
        (tolerance + (δ + ε) * ‖op y (fun _ => .scalar)‖) := by
  intro φ op
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (correctedSite row col r a σ U n hn Ω hτ x (chartWords r u D T) y) _).trans
    (add_le_add ?_ ?_)
  · exact (correctedSite_error row col r f a σ U n hn Ω hτ hU x
      (chartWords r u D T) y radius near).trans
      (mul_le_mul_of_nonneg_right (chartWords_arch_mass r u D T φ)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans near)))
  · change ‖(∑ w, φ (chartWords r u D T w) * op y w) - model‖ ≤ _
    rw [chartWords_arch_eq, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add hm ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (chartWords_arch_residual r u D T φ M hd ht) (norm_nonneg _)

set_option maxHeartbeats 1500000 in
include hU in
theorem chartWords_model_error {V : Type} (u : V → MarkParam I J) (D : MvPolynomial V F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (M : Word I J r → ℂ) (y : MarkPower I J r)
    {radius δ ε : ℝ}
    (near : ‖gridTensor row col r U f a (some x) - y‖ ≤ radius)
    (hd : ‖σ (eval (fun i => gridNode F (x i)) (rename u D)) -
      ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ)
    (ht : ∑ w, ‖M w - σ (eval (fun i => gridNode F (x i)) (T w))‖ ≤ ε)
    :
    let φ := σ.toRingHom.comp (eval (fun i => gridNode F (x i)))
    let op := tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)
    ‖φ (contract row col r f a (chartWords r u D T)) - ∑ w, M w * op y w‖ ≤
      (‖φ (rename u D)‖ + 2 * ∑ w, ‖φ (T w)‖) * (‖op‖ * radius) +
        (ε * ‖op y‖ + (δ + ε) * ‖op y (fun _ => .scalar)‖) := by

  intro φ op
  apply chartWords_site_error row col r f a σ U n hn Ω hτ hU x u D T M y _ near hd ht
  change ‖(∑ w, φ (T w) * op y w) - ∑ w, M w * op y w‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ w) (norm_nonneg _)

end
end Q484.HeightGrid
