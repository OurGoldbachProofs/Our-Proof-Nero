import Q484.Readout.CharacterJet
import Q484.Readout.DirectChartError

namespace Q484.Readout
open Q484.PositiveSection Q484.Smooth Matrix MvPolynomial
noncomputable section

def additiveCorrection {σ : Type} (δ : ℂ) : MvPolynomial (Unit ⊕ σ) ℂ :=
  C (-δ) * X (.inl ())

theorem additiveCorrection_degree {σ : Type} (δ : ℂ) :
    (additiveCorrection (σ := σ) δ).totalDegree ≤ 1 := by
  unfold additiveCorrection
  exact (totalDegree_mul _ _).trans (by simp)

theorem additiveCorrection_norm {σ : Type} (δ : ℂ) (v : Unit ⊕ σ → ℂ)
    (hv : ∀ j, ‖v j‖ = 1) : ‖eval v (additiveCorrection δ)‖ ≤ ‖δ‖ := by
  simp [additiveCorrection, norm_mul, hv]

set_option maxHeartbeats 2000000 in
theorem correctedCharacterJet {I V G σ : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G] {N d : ℕ} [NeZero N]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (i : Fin d) (p : Option I → I → Fin d) (x : FullGrid I N) (r : ℝ) (v : Fin d → ℂ)
    (z : Unit ⊕ σ → ℂ) (hz : z (.inl ()) = (x.1.val : ℂ) / N + (r : ℂ) * v i) :
    let ψ := fun y : FullGrid I N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m y).val / N)
    let w := fun _ : FullGrid I N => fun j => characterDirection H δ i p (Pi.single j 1)
    HasSum (fun k => stationJetCoeff ψ w x k * (r : ℂ) ^ (∑ j, k j) * ∏ j, v j ^ k j)
      ((∏ j, character e exp (m j) (exp (t.symm (gridLog e t u x j)) +
          exp (t.symm (fun l => (r : ℂ) * v (p j l))))) *
        Complex.exp (eval z (additiveCorrection δ))) := by
  intro ψ w
  have h : eval z (additiveCorrection δ) =
      -(x.1.val : ℂ) * δ / N - ((r : ℂ) * v i) * δ := by
    rw [additiveCorrection, map_mul, eval_C, eval_X, hz]
    ring
  rw [h, mul_comm _ (Complex.exp _)]
  exact characterJet e exp ker t u H m a δ hp hu i p x r v

end
end Q484.Readout

