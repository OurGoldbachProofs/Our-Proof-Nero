import Q484.Readout.RowFiniteIdeal
import Q484.Local.JetEnvelope

open NumberField Q484.Smooth Q484.Readout Q484.Local
open scoped NumberField

namespace Q484.Projection

theorem heightIdeal {D L : Type} [Field L] [NumberField L]
    (x : D → L) (f : FinitePlace L → ℝ) (a : InfinitePlace L → ℝ) {H : ℝ}
    (hf : ∀ v, 0 ≤ f v) (ha : ∀ v, 0 ≤ a v)
    (hxf : ∀ (v : FinitePlace L) k, v (x k) ≤ Real.exp (f v))
    (hxa : ∀ (v : InfinitePlace L) k, ‖v.embedding (x k)‖ ≤ Real.exp (a v))
    (hc : ∀ s, coefficientCost s f a ≤ H) :
    ∃ J : Ideal (𝓞 L), J ≠ ⊥ ∧ normalizedLogNorm J ≤ H ∧
      (∀ k, IdealClears J (x k)) ∧
      jointEnvelope (K := L) (fun z => ∃ k, x k = z) H ∧
      ∀ [Fintype D] {W : Type} (P : W → MvPolynomial D L) (d : ℕ) (B : ℝ),
        (∀ w, (P w).totalDegree ≤ d) →
        jointEnvelope (K := L) (fun z => ∃ w m, (P w).coeff m = z) B →
        jointEnvelope (K := L) (fun z => ∃ w, MvPolynomial.eval x (P w) = z)
          (B + H * d + Real.log (((d : ℝ) + 1) ^ Fintype.card D)) := by
  obtain ⟨J, hJ, hN, hclear⟩ := rowFiniteIdeal f a hf ha hc
  have hx : jointEnvelope (K := L) (fun z => ∃ k, x k = z) H := by
    refine ⟨f, a, hf, ha, ?_, ?_, hc⟩
    · rintro v _ ⟨k, rfl⟩
      exact hxf v k
    · rintro v _ ⟨k, rfl⟩
      exact hxa v k
  refine ⟨J, hJ, hN, fun k => hclear (x k) (fun v => hxf v k), hx, ?_⟩
  intro _ W P d B hd hcoeff
  exact jetEnvelope P x _ d B H hd hcoeff hx (fun _ hz => hz)

end Q484.Projection
