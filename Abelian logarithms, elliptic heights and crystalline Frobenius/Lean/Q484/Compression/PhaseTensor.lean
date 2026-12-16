import Q484.Compression.PhaseFactor
import Q484.Compression.TaylorReindex
import Q484.Compression.TaylorProduct

noncomputable section
namespace Q484.Compression
open MvPolynomial Q484.Smooth
open scoped Kronecker

variable {ι σ G : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G]

def properTaylor (full : Finset σ) (J : ℕ) (Q : MvPolynomial σ ℂ) :
    Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ :=
  Matrix.of fun a b =>
    if b.val ≤ a.val then Q.coeff (properExponent full (a.val - b.val)) else 0

set_option synthInstance.maxSize 512 in
theorem phase_tensor (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ)
    (r : ι → ℂ) (full : Finset σ) (m J : ℕ)
    (c : ↥full → ℂ) (χ : ↥full → AddChar G ℂ) :
    let K := J + full.card*(m-1)
    let v := phaseCoordinates S E r
    let e := taylorReindex G full m J
    let Q := phaseCoupling K expWeight (∑ i ∈ fullᶜ, C (v i) * X i)
    let B := fun j : ↥full => truncatedProductMatrix (m := m)
      (fun g i => c j * χ j g * v j.val ^ i.val / (i.val.factorial : ℂ))
    Matrix.diagonal (fun t : ↥full → G => ∏ j, c j * χ j (t j)) ⊗ₖ
      retainedMatrix full m J (polyMul (phaseCoupling K expWeight (phase S (rowForm E) r))) =
      (piMatrix B ⊗ₖ properTaylor full J Q).submatrix e e := by
  intro K v e Q B
  ext a b
  change Matrix.diagonal (fun t : ↥full → G => ∏ j, c j * χ j (t j)) a.1 b.1 *
    retainedMatrix full m J (polyMul (phaseCoupling K expWeight (phase S (rowForm E) r))) a.2 b.2 =
    piMatrix B (e a).1 (e b).1 * properTaylor full J Q (e a).2 (e b).2
  unfold B
  rw [Matrix.diagonal_apply, phase_factor_entry S E r full m J a.2 b.2,
    taylor_product_factor c χ (fun j => v j.val) (e a).1 (e b).1]
  simp only [e, taylorReindex_fst, taylorReindex_snd, properTaylor,
    Matrix.of_apply, Q, v, K]
  by_cases h : a.1 = b.1 <;>
    by_cases h' : (retainedBoxEquiv full m J b.2).1 ≤ (retainedBoxEquiv full m J a.2).1 <;>
    simp [h,h',mul_assoc]

end Q484.Compression


