import Q484.Spectral.GaugeMatrix
import Q484.Spectral.Padding

namespace Q484.Spectral

/-! Lines 4878–4886. The source time is j, the destination time j+1. -/

variable {A r s j : ℕ} {K : Type*} [Field K]

def transitionPair (j y' y : ℕ) : ℤ × ℤ :=
  ((y' : ℤ) - y, (y : ℤ) - j * ((y' : ℤ) - y))

def assignedTransition (r s j : ℕ) (c : Fin A → K) :
    Matrix (Fin (packingBound A r s)) (Fin (packingBound A r s)) K :=
  Matrix.of fun y' y => ∑ i : Fin A,
    if transitionPair j y'.val y.val = (↑(i.val % r), ↑(i.val / r)) then c i else 0

theorem assignedTransition_unused (c : Fin A → K)
    (y' y : Fin (packingBound A r s))
    (h : ∀ i : Fin A, transitionPair j y'.val y.val ≠ (↑(i.val % r), ↑(i.val / r))) :
    assignedTransition r s j c y' y = 0 := by
  rw [assignedTransition, Matrix.of_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

theorem transitionPair_iff (hr : 0 < r) (hj : j + 1 ≤ s)
    (u v : Fin r × Fin (packingBound A r s)) (i : Fin A) :
    ((u.1 = v.1 ∧ (u.2.val : ℤ) - v.2.val = u.1.val) ∧
      transitionPair j u.2.val v.2.val = (↑(i.val % r), ↑(i.val / r))) ↔
    packingEmbedding A r s (j+1) hr hj i = u ∧
      packingEmbedding A r s j hr (by omega) i = v := by
  simp only [transitionPair, Prod.ext_iff, Fin.ext_iff]
  change ((_ ∧ _) ∧ _ ∧ _) ↔
    (i.val % r = u.1.val ∧ i.val / r + (j + 1) * (i.val % r) = u.2.val) ∧
      (i.val % r = v.1.val ∧ i.val / r + j * (i.val % r) = v.2.val)
  rw [Nat.add_mul, one_mul]
  constructor
  · rintro ⟨⟨ha, hd⟩, he, hb⟩
    rw [he, ← Int.natCast_mul] at hb
    omega
  · rintro ⟨⟨ha, hd⟩, he, hb⟩
    have ht : (u.2.val : ℤ) - v.2.val = ↑(i.val % r) := by omega
    rw [ht, ← Int.natCast_mul]
    omega

theorem assignedTransition_zero (hr : 0 < r) (hj : j + 1 ≤ s) (c : Fin A → K) :
    (gaugeMatrix r (assignedTransition r s j c)).map (Polynomial.eval 0) =
      padMatrix (packingEmbedding A r s (j+1) hr hj)
        (packingEmbedding A r s j hr (by omega)) (Matrix.diagonal c) := by
  rw [gaugeMatrix_zero]
  ext u v
  rw [Matrix.of_apply, padMatrix, Matrix.mul_apply]
  by_cases h : u.1 = v.1 ∧ (u.2.val : ℤ) - v.2.val = u.1.val
  · rw [ite_eq_left h, assignedTransition, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have he := transitionPair_iff hr hj u v i
    simp only [h, true_and] at he
    simp only [paddingMatrix, Matrix.of_apply, he]
    by_cases hu : packingEmbedding A r s (j+1) hr hj i = u <;>
      by_cases hv : packingEmbedding A r s j hr (by omega) i = v <;> simp [hu, hv]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have he := transitionPair_iff hr hj u v i
    simp only [h, false_and, false_iff] at he
    simp only [paddingMatrix, Matrix.of_apply]
    by_cases hu : packingEmbedding A r s (j+1) hr hj i = u
    · rw [ite_eq_right (show packingEmbedding A r s j hr (by omega) i ≠ v from
        fun hv => he ⟨hu, hv⟩), mul_zero]
    · rw [ite_eq_right hu, zero_mul, zero_mul]

variable {ι κ : Type*}

def assignedBlocks (c : Fin A → Matrix ι κ K) :
    Matrix (Fin A × ι) (Fin A × κ) K :=
  Matrix.of fun x y => if x.1 = y.1 then c x.1 x.2 y.2 else 0

noncomputable def blockGauge (r s j : ℕ) (c : Fin A → Matrix ι κ K) :
    Matrix ((Fin r × Fin (packingBound A r s)) × ι)
      ((Fin r × Fin (packingBound A r s)) × κ) (Polynomial K) :=
  Matrix.of fun x y =>
    gaugeMatrix r (assignedTransition r s j (fun i => c i x.2 y.2)) x.1 y.1

theorem blockGauge_zero [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hr : 0 < r) (hj : j + 1 ≤ s) (c : Fin A → Matrix ι κ K) :
    (blockGauge r s j c).map (Polynomial.eval 0) =
      padMatrix (packingWithCopies ι A r s (j+1) hr hj)
        (packingWithCopies κ A r s j hr (by omega)) (assignedBlocks c) := by
  let e := packingEmbedding A r s (j+1) hr hj
  let f := packingEmbedding A r s j hr (by omega)
  let E := packingWithCopies ι A r s (j+1) hr hj
  let F := packingWithCopies κ A r s j hr (by omega)
  ext ⟨u, a⟩ ⟨v, b⟩
  change ((gaugeMatrix r (assignedTransition r s j (fun i => c i a b))).map
    (Polynomial.eval 0)) u v = padMatrix E F (assignedBlocks c) (u, a) (v, b)
  rw [assignedTransition_zero hr hj]
  change padMatrix e f (Matrix.diagonal (fun i => c i a b)) u v = _
  by_cases hu : u ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hu
    by_cases hv : v ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hv
      rw [padMatrix_apply]
      change _ = padMatrix E F (assignedBlocks c) (E (i,a)) (F (k,b))
      rw [padMatrix_apply]
      simp [Matrix.diagonal_apply, assignedBlocks]
    · have hy : (v, b) ∉ Set.range F := by
        rintro ⟨x, hx⟩
        exact hv ⟨x.1, congrArg Prod.fst hx⟩
      rw [padMatrix_zero_col _ _ _ _ _ hv, padMatrix_zero_col _ _ _ _ _ hy]
  · have hx : (u, a) ∉ Set.range E := by
      rintro ⟨x, hx⟩
      exact hu ⟨x.1, congrArg Prod.fst hx⟩
    rw [padMatrix_zero_row _ _ _ _ _ hu, padMatrix_zero_row _ _ _ _ _ hx]

end Q484.Spectral
