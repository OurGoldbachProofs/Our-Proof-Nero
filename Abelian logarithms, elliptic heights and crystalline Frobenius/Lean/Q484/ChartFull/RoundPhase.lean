import Q484.Readout.CorrectedCharacterJet

namespace Q484.ChartFull
open Q484.Readout Q484.PositiveSection Q484.Smooth Matrix MvPolynomial

theorem phaseDegree {σ : Type} {P : MvPolynomial (Unit ⊕ σ) ℂ} {M D : ℕ}
    (δ : ℂ) (hd : P.totalDegree + M ≤ D) :
    P.totalDegree + M * (additiveCorrection (σ := σ) δ).totalDegree ≤ D := by
  exact le_trans (Nat.add_le_add_left
    (show M * (additiveCorrection (σ := σ) δ).totalDegree ≤ M by
      simpa using Nat.mul_le_mul_left M (additiveCorrection_degree (σ := σ) δ)) _) hd

theorem phaseNorm {σ : Type} {δ : ℂ} {L : ℝ}
    (hδ : ‖δ‖ ≤ L) (z : Unit ⊕ σ → ℂ) (hz : ∀ l, ‖z l‖ = 1) :
    ‖eval z (additiveCorrection δ)‖ ≤ L :=
  (additiveCorrection_norm δ z hz).trans hδ

theorem phaseBudget {σ : Type} [Fintype σ] (P : MvPolynomial (Unit ⊕ σ) ℂ)
    (δ : ℂ) (M bits D : ℕ) (z : Unit ⊕ σ → ℂ) (f : ℂ) {W H₀ A₀ err : ℝ}
    (hw : ∀ l, ‖z l‖ ≤ W) (happ : ‖eval z P - f‖ ≤ H₀ * (1/2:ℝ)^M)
    (hsize : 8 * (‖δ‖ * W) ≤ (M:ℝ))
    (budget : 2/(2:ℝ)^bits * (((D:ℝ)+1)^Fintype.card (Unit ⊕ σ) * W^D) +
      (H₀ * Real.exp (‖δ‖ * W) + 2*A₀) * (1/2:ℝ)^M ≤ err) (hnorm : ‖f‖ ≤ A₀) :
    (∀ l, ‖z l‖ ≤ W) ∧ ‖eval z P - f‖ ≤ H₀ * (1/2:ℝ)^M ∧
    8 * ‖eval z (additiveCorrection δ)‖ ≤ (M:ℝ) ∧
    2/(2:ℝ)^bits * (((D:ℝ)+1)^Fintype.card (Unit ⊕ σ) * W^D) +
      (H₀ * Real.exp ‖eval z (additiveCorrection δ)‖ + 2*‖f‖) * (1/2:ℝ)^M ≤ err := by
  have hz : ‖eval z (additiveCorrection δ)‖ ≤ ‖δ‖ * W := by
    rw [additiveCorrection, map_mul, eval_C, eval_X, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)
  have hpos : 0 ≤ H₀ := by
    by_contra! hh
    exact (not_lt_of_ge ((norm_nonneg _).trans happ))
      (mul_neg_of_neg_of_pos hh (by positivity))
  refine ⟨hw, happ, le_trans (mul_le_mul_of_nonneg_left hz (by norm_num)) hsize, ?_⟩
  refine le_trans ?_ budget
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hpos)
      (mul_le_mul_of_nonneg_left hnorm (by norm_num))) (by positivity))

theorem phaseHasSum {I V G σ : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G] {N d : ℕ} [NeZero N]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (i : Fin d) (p : Option I → I → Fin d) (r : ℝ)
    (z : FullGrid I N → (Fin d → ℂ) → Unit ⊕ σ → ℂ) (bad : Finset (FullGrid I N))
    (hz : ∀ x ∉ bad, ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) →
      z x v (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v i) :
    let ψ := fun y : FullGrid I N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m y).val / N)
    let w := fun _ : FullGrid I N => fun j => characterDirection H δ i p (Pi.single j 1)
    ∀ x ∉ bad, ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => stationJetCoeff ψ w x k * (r : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
        ((∏ j, character e exp (m j) (exp (t.symm (gridLog e t u x j)) +
            exp (t.symm (fun l => (r : ℂ) * v (p j l))))) *
          Complex.exp (eval (z x v) (additiveCorrection δ))) := by
  intro ψ w x hx v hv
  exact correctedCharacterJet e exp ker t u H m a δ hp hu i p x r v (z x v) (hz x hx v hv)

end Q484.ChartFull

