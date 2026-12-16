import Q484.Spectral.PackedGauge

namespace Q484.Spectral

open Matrix

variable {K X Y Z X' Y' Z' : Type*} [Field K] [Fintype Y] [Fintype Y']

theorem gaugeSubmatrixMul (f : X' → X) (e : Y' ≃ Y) (g : Z' → Z)
    (A : Matrix X Y K) (B : Matrix Y Z K) :
    (A * B).submatrix f g = A.submatrix f e * B.submatrix e g := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.sum_comp (fun k => A (f i) k * B k (g j))).symm

variable [DecidableEq Y] [DecidableEq Y']

theorem gaugeProduct_reindex (e : Y' ≃ Y) (A : ℕ → Matrix Y Y K) (n : ℕ) :
    (gaugeProduct A n).submatrix e e =
      gaugeProduct (fun j => (A j).submatrix e e) n := by
  induction n with
  | zero =>
    ext i j
    simp [gaugeProduct, Matrix.one_apply]
  | succ n ih =>
    rw [gaugeProduct, gaugeSubmatrixMul e e e, ih, gaugeProduct]

theorem gaugeEndpoints_reindex (e : Y' ≃ Y) (L : Matrix X Y K)
    (A : ℕ → Matrix Y Y K) (R : Matrix Y Z K) (n : ℕ) :
    L * gaugeProduct A n * R = L.submatrix id e *
      gaugeProduct (fun j => (A j).submatrix e e) n * R.submatrix e id := by
  change (L * gaugeProduct A n * R).submatrix id id = _
  rw [gaugeSubmatrixMul id e id, gaugeSubmatrixMul id e e, gaugeProduct_reindex]

theorem gaugeRank_reindex (e : Y' ≃ Y) (A : Matrix Y Y K) :
    (A.submatrix e e).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  have h : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    simp
  have hle : ((A.submatrix e e).submatrix e.symm e.symm).rank ≤
      (A.submatrix e e).rank := Matrix.rank_submatrix_le _ _ _
  rw [h] at hle
  exact hle

variable {I H α β : Type*} [DecidableEq I] [DecidableEq H]
  [Fintype I] [Fintype H] {A r s : ℕ}

theorem packedGauge_reindex (hr : 0 < r) (x : K) (hx : x ≠ 0)
    (c : ℕ → Fin A → Matrix H H K)
    (C : ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) K)
    (L : Matrix α ((Fin r × Fin (packingBound A r s)) × (I × H)) K)
    (R : Matrix ((Fin r × Fin (packingBound A r s)) × (I × H)) β K) :
    let e := chainPacking (I × H) A r s hr
    let D := fun j => diagonal (packedWeight r (packingBound A r s) I H x j)
    let E := fun j => diagonal (fun u => (packedWeight r (packingBound A r s) I H x j u)⁻¹)
    let P := fun j => padMatrix (e (j+1)) (e j) (C j)
    let f := (repeatEquiv r (packingBound A r s) I H).symm
    let correction := fun j => (E (j+1) * P j * D j).submatrix f f
    (L * gaugeProduct (fun j =>
      (blockGauge r s j (repeatedInput I (c j))).map (Polynomial.eval x) + P j) s * R =
      (L * D s).submatrix id f * gaugeProduct (fun j =>
        Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) K)
          (compressedGauge r s j x (c j)) + correction j) s * (E 0 * R).submatrix f id) ∧
    ∀ j, (correction j).rank = (C j).rank := by
  intro e D E P f correction
  obtain ⟨h, hRank⟩ := packedGauge_chain (s := s) hr x hx c C L R
  constructor
  · exact h.trans (gaugeEndpoints_reindex f (L * D s)
      (fun j => packedMain I r s j x (c j) + E (j+1) * P j * D j) (E 0 * R) s)
  · intro j
    exact (gaugeRank_reindex f (E (j+1) * P j * D j)).trans (hRank j)

end Q484.Spectral
