import Q484.Compression.MarkedBlock
import Q484.Compression.PhaseTensor

noncomputable section
namespace Q484.Compression
open MvPolynomial Q484.Smooth
open scoped Kronecker

variable {η : Type*} [Fintype η] [DecidableEq η]

theorem marked_transport {X Y P : Type*} (e : X ≃ Y × P)
    (A : η → Matrix X X ℂ) (B : η → Matrix Y Y ℂ) (Q : η → Matrix P P ℂ)
    (h : ∀ k, A k = (B k ⊗ₖ Q k).submatrix e e) :
    let f := (e.prodCongr (Equiv.refl η)).trans (Equiv.prodAssoc Y P η)
    Matrix.blockDiagonal A =
      (∑ k, B k ⊗ₖ markedBlock (Q k) k).submatrix f f := by
  intro f
  let g := e.prodCongr (Equiv.refl η)
  have hh : Matrix.blockDiagonal A =
      (Matrix.blockDiagonal (fun k => B k ⊗ₖ Q k)).submatrix g g := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change Matrix.blockDiagonal A (x,i) (y,j) =
      Matrix.blockDiagonal (fun k => B k ⊗ₖ Q k) (e x,i) (e y,j)
    simp only [Matrix.blockDiagonal_apply,h,Matrix.submatrix_apply]
  rw [hh,blockDiagonal_kronecker_markedBlock]
  rfl

variable {ι σ G : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G]

set_option synthInstance.maxSize 512 in
theorem marked_phase (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ)
    (r : η → ι → ℂ) (full : Finset σ) (m J : ℕ)
    (c : η → ↥full → ℂ) (χ : η → ↥full → AddChar G ℂ) :
    let K := J + full.card*(m-1)
    let v := fun k => phaseCoordinates S E (r k)
    let e := taylorReindex G full m J
    let f := (e.prodCongr (Equiv.refl η)).trans
      (Equiv.prodAssoc (↥full → G × Fin m) (JetIndex (fullᶜ).card J) η)
    let Q := fun k => phaseCoupling K expWeight (∑ i ∈ fullᶜ, C (v k i) * X i)
    let B := fun k (j : ↥full) => truncatedProductMatrix (m := m)
      (fun g i => c k j * χ k j g * v k j.val ^ i.val / (i.val.factorial : ℂ))
    Matrix.blockDiagonal (fun k =>
      Matrix.diagonal (fun t : ↥full → G => ∏ j, c k j * χ k j (t j)) ⊗ₖ
        retainedMatrix full m J (polyMul (phaseCoupling K expWeight (phase S (rowForm E) (r k))))) =
      (∑ k, piMatrix (B k) ⊗ₖ markedBlock (properTaylor full J (Q k)) k).submatrix f f := by
  intro K v e f Q B
  exact marked_transport e _ (fun k => piMatrix (B k)) (fun k => properTaylor full J (Q k))
    (fun k => phase_tensor S E (r k) full m J (c k) (χ k))

end Q484.Compression
