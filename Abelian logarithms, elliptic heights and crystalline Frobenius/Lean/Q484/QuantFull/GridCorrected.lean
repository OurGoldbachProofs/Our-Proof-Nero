import Q484.QuantFull.Corrected
import Q484.OneEquation.GridInteger
import Q484.Readout.JetBridge

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Quant Q484.OneEquation Q484.CompareFull MvPolynomial
open scoped Matrix
variable {ι K : Type} [Fintype ι] [DecidableEq ι]
    [NormedField K] [CharZero K] {r u d : ℕ} {E : ℝ} {z : ι → K}
    {B : Type} [Field B] [CharZero B] [Algebra B ℂ]

omit [Fintype ι] [DecidableEq ι] in
theorem evalJet (w : ι → ℂ) (f : MvPolynomial ι ℚ) :
    eval₂Hom (algebraMap B ℂ) w (MvPolynomial.map (algebraMap ℚ B) f) =
      aeval w f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,eval₂Hom_X',aeval_X,hf]

noncomputable def wordEquiv (k : ℕ) (e : Fin d ≃ Letter ι) :
    (Fin k → Fin d) ≃ (Fin k → Letter ι) :=
  Equiv.arrowCongr (Equiv.refl _) e

theorem tensorPermute (k : ℕ) (e : Fin d ≃ Letter ι)
    (M : Matrix (Letter ι) (Letter ι) ℂ) (y : (Fin k → Letter ι) → ℂ) :
    tensorAction k (M.submatrix e e) (y ∘ wordEquiv k e) =
      (tensorAction k M y) ∘ wordEquiv k e := by
  funext w
  change (∑ v : Fin k → Fin d, (∏ i, M (e (w i)) (e (v i))) * y (wordEquiv k e v)) =
    ∑ v : Fin k → Letter ι, (∏ i, M (e (w i)) (v i)) * y v
  exact Fintype.sum_equiv (wordEquiv k e) _ _ (fun _ => rfl)

noncomputable def gridJets (B : Type) [Field B] [CharZero B] (x : QuantitativeInput r u E z)
    (n : ℕ) (e : Fin d ≃ Letter ι) :=
  let k := Fintype.card ι * r
  fun w : Fin k → Fin d => MvPolynomial.map (algebraMap ℚ B)
    (jetTensor k (fun i => (x.a n i : ℚ)) (jetDirection ι ℚ)
      (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (wordEquiv k e w))

theorem gridCorrected (x : QuantitativeInput r u E z)
    (n : ℕ) (e : Fin d ≃ Letter ι) (τ : ℂ) (U : Matrix ι ι ℂ) (w : ι → ℤ) :
    let k := Fintype.card ι * r
    let y := fun i => (w i : ℂ)
    let M := periodDiagonal τ U * jetMatrix y
    sampleDirection (gridJets B x n e) w (fun _ => (M.submatrix e e)ᵀ) =
      (x.corrected n τ U y) ∘ wordEquiv k e := by
  intro k y M
  rw [grid_direction]
  unfold QuantitativeInput.corrected
  simp only [gridJets,evalJet]
  rw [← tensorPermute,← jetTensor_evaluate]
  rfl

#print axioms gridCorrected
end Q484.QuantTheta
