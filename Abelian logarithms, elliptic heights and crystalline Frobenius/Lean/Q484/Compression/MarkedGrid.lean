import Q484.Compression.MarkedPhase
import Q484.Compression.MarkedRank
import Q484.Compression.GridLabels

noncomputable section
namespace Q484.Compression
open MvPolynomial Q484.Smooth
open scoped Kronecker

variable {η : Type*} [Fintype η] [DecidableEq η]

theorem marked_cost {P : Type*} [Fintype P] (Q : η → Matrix P P ℂ)
    (b : η → ℕ) (D : ℕ) (h : ∀ k, b k ≤ D) :
    ∑ k, b k * (markedBlock (Q k) k).rank ≤ D * Fintype.card (P × η) := by
  refine le_trans ?_ (Nat.mul_le_mul_left D (sum_rank_markedBlock_le Q))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (h k)

theorem marked_reverse {X Y : Type*} (f : X ≃ Y)
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (h : A = B.submatrix f f) :
    A.submatrix f.symm f.symm = B := by
  rw [h]
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

variable {ι σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] {N : ℕ} [NeZero N]
    (H : AddSubgroup (τ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 600000 in
theorem marked_grid (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ)
    (r : η → ι → ℂ) (full : Finset σ) (m J : ℕ)
    (c : η → ↥full → ℂ) (δ : η → ↥full → τ → ℤ) (z : ↥full → ((τ → ℤ) →+ ℂ))
    (hv : ∀ k (j : ↥full), phaseCoordinates S E (r k) j.val = z j (δ k j)) :
    let K := J + full.card*(m-1)
    let v := fun k => phaseCoordinates S E (r k)
    let e := taylorReindex H full m J
    let f := (e.prodCongr (Equiv.refl η)).trans
      (Equiv.prodAssoc (↥full → H × Fin m) (JetIndex (fullᶜ).card J) η)
    let Q := fun k => phaseCoupling K expWeight (∑ i ∈ fullᶜ, C (v k i) * X i)
    let B := fun k (j : ↥full) => truncatedProductMatrix (m := m)
      (fun g i => c k j * gridLabel H (δ k j) g * z j (δ k j) ^ i.val / (i.val.factorial : ℂ))
    let T := Matrix.blockDiagonal (fun k =>
      Matrix.diagonal (fun t : ↥full → H => ∏ j, c k j * gridLabel H (δ k j) (t j)) ⊗ₖ
        retainedMatrix full m J (polyMul (phaseCoupling K expWeight (phase S (rowForm E) (r k)))))
    (T.submatrix f.symm f.symm -
      ∑ k, piMatrix (B k) ⊗ₖ markedBlock (properTaylor full J (Q k)) k).rank = 0 := by
  intro K v e f Q B T
  have h := marked_phase S E r full m J c (fun k j => gridLabel H (δ k j))
  have he : T = (∑ k, piMatrix (B k) ⊗ₖ markedBlock (properTaylor full J (Q k)) k).submatrix f f := by
    unfold B
    simp only [← hv]
    exact h
  rw [marked_reverse f T _ he, sub_self, Matrix.rank_zero]

end Q484.Compression
