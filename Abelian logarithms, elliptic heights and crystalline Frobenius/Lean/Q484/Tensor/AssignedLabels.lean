import Q484.Tensor.AssignedRank
import Q484.Tensor.AssignedBlocks
import Q484.Smooth.SliceDiagonal

namespace Q484.Tensor
open Q484.Compression Q484.Smooth Q484.Spectral

variable {I H A S E : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] {s ρ : ℕ}

theorem assignedLabels (I : Type) [Fintype I] [DecidableEq I] (M : A → Matrix H H ℂ) :
    (repeatedBlock I (Matrix.blockDiagonal M)).submatrix
      (assignedEquiv H A I).symm (assignedEquiv H A I).symm =
    assignedBlocks (repeatedInput I (fun a => M ((Fintype.equivFin A).symm a))) := by
  let e := assignedEquiv H A I
  have h := repeatedBlock_assigned I M
  dsimp only at h
  rw [← h]
  ext x y
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply, Matrix.submatrix_apply]
    using (inclusion_conjugate_entry e.toEmbedding (repeatedBlock I (Matrix.blockDiagonal M))
      (e.symm x) (e.symm y)).symm

theorem assignedLabelChain (letter : Fin s → Fin 2 → S) (M : S → A → Matrix H H ℂ)
    (D : S → Matrix ((H × A) × I) ((H × A) × I) ℂ)
    (L : Matrix E ((H × A) × I) ℂ) (R : Matrix ((H × A) × I) E ℂ)
    {B : ℝ} (hb : ∀ a x y, ‖D a x y‖ ≤ B)
    (hr : ∀ i b, (D (letter i b)).rank ≤ ρ) :
    let e := (assignedEquiv H A I).symm
    let c := fun i b a => M (letter i b) ((Fintype.equivFin A).symm a)
    ∃ (P : Fin s → Fin 2 → Matrix (Fin (Fintype.card A) × (I × H)) (Fin ρ) ℂ)
      (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin (Fintype.card A) × (I × H)) ℂ),
    (∀ i b x k, ‖P i b x k‖ ≤ 1) ∧ (∀ i b k y, ‖Q i b k y‖ ≤ B) ∧
    (∀ i b, (P i b * Q i b).rank ≤ ρ) ∧
    (∀ i b, P i b * Q i b = (D (letter i b)).submatrix e e) ∧
    ∀ (w : Fin s → Fin 2) (order : List (Fin s)),
      L.submatrix id e * (order.map fun i =>
        assignedBlocks (repeatedInput I (c i (w i))) + P i (w i) * Q i (w i)).prod *
          R.submatrix e id =
        L * (order.map fun i => repeatedBlock I (Matrix.blockDiagonal (M (letter i (w i)))) +
          D (letter i (w i))).prod * R := by
  intro e c
  exact assignedRankChain e letter (fun a => repeatedBlock I (Matrix.blockDiagonal (M a)))
    D c L R hb hr (fun i b => assignedLabels I (M (letter i b)))

variable {J T : Type} [Fintype J] [DecidableEq J] {Z : J → Type}
  [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)] {n : ℕ}

noncomputable def labelValue (f : T → ℂ) (terms : List (ℂ × List T)) : ℂ :=
  (terms.map fun t => t.1 * (t.2.map f).prod).sum

private theorem labelDiagonal {Y : Type} [Fintype Y] [DecidableEq Y]
    (f : T → Y → ℂ) (terms : List (ℂ × List T)) :
    station (fun l => Matrix.diagonal (f l)) terms =
      Matrix.diagonal (fun y => labelValue (fun l => f l y) terms) := by
  unfold station labelValue
  induction terms with
  | nil =>
    ext x y
    simp [Matrix.diagonal_apply]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [diagonal_word_prod]
    ext x y
    by_cases h : x = y <;> simp [h]

omit [Fintype I] [Fintype H] in
/-- The product labels may vary with the block and the internal coordinate.
Only their product has to be independent of the copy index. -/
theorem assignedProductLabels (e : (Fin n × (I × H)) ≃ (∀ j, Z j))
    (d : T → ∀ j, Z j → ℂ) (f : T → Fin n → H → ℂ)
    (hd : ∀ l a i h, (∏ j, d l j (e (a,i,h) j)) = f l a h)
    (terms : List (ℂ × List T)) :
    (station (fun l => Matrix.diagonal (fun y : ∀ j, Z j => ∏ j, d l j (y j)))
      terms).submatrix e e =
      assignedBlocks (repeatedInput I (fun a =>
        Matrix.diagonal (fun h => labelValue (fun l => f l a h) terms))) := by
  rw [labelDiagonal]
  ext ⟨a,i,h⟩ ⟨b,k,g⟩
  by_cases ha : a = b <;> by_cases hi : i = k <;>
    simp [assignedBlocks, repeatedInput, Matrix.one_apply,
      Matrix.diagonal_apply, e.injective.eq_iff, ha, hi, hd]

end Q484.Tensor
