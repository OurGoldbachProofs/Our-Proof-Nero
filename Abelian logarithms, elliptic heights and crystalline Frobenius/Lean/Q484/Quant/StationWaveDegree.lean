import Q484.Mixed.WaveLetter
import Q484.Tensor.SliceMatrix
import Q484.Smooth.SliceWord
import Q484.Smooth.WaveTransfer

namespace Q484.Quant
open Q484.Mixed Q484.Local Q484.Tensor Q484.Smooth MvPolynomial
open scoped Classical

variable {F Row Drow ι Place : Type} [Field F] [Fintype Row] [Fintype Drow]
    {rows window d : ℕ} {y : ℝ}

theorem station_wave_degree
    (packets : waveDomain rows window y → Matrix (Row × Drow) (Row × Drow) (MvPolynomial ι F))
    (hp : ∀ u i j, (packets u i j).totalDegree ≤ d)
    (perm : Place → Equiv.Perm (Row × Drow))
    (correction : Matrix (Row × Drow) (Row × Drow) F)
    (lift : Place → Fin (rows*window) × Bool → ℤ → Matrix (Row × Drow) (Row × Drow) F)
    (index : Fin (rows*window) × Bool → ℕ → ℤ)
    (w : Fin (rows*window) × Bool → ℕ → F)
    (offset : Fin (rows*window) × Bool → Matrix (Row × Drow) (Row × Drow) F) :
    let shift := fun v t z => waveShear (perm v) (letterRaw packets t z)
    let op := fun v t z => shift v t z * (waveShear (perm v) correction).map C + (lift v t z).map C
    let poly := fun v t =>
      (∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial ι F) • op v t (index t k)) + (offset t).map C
    ∀ v t i j, (poly v t i j).totalDegree ≤ d := by
  intro shift op poly v t i j
  have hs (z : ℤ) (a b : Row × Drow) : (shift v t z a b).totalDegree ≤ d := by
    change (letterRaw packets t z (perm v a) (perm v b)).totalDegree ≤ d
    unfold letterRaw
    split
    · exact hp _ _ _
    · simp
  have ho (z : ℤ) : (op v t z i j).totalDegree ≤ d := by
    simp only [op, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (totalDegree_mul _ _).trans (by simpa using hs z i k)
  simp only [poly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (totalDegree_mul _ _).trans (by simpa using ho (index t k))

theorem station_wave_term_degree [DecidableEq Row] [DecidableEq Drow] {J : Type}
    (poly : Place → Fin (rows*window) × Bool → Matrix (Row × Drow) (Row × Drow) (MvPolynomial ι F))
    (hp : ∀ v t i j, (poly v t i j).totalDegree ≤ d)
    (out : Matrix J (Row × Drow) F) (input : Matrix (Row × Drow) J F)
    (v : Place) (i : (Fin (rows*window) → Bool) × J) (j : J) :
    (sliceMatrix (poly v) word (out.map C) (input.map C) i j).totalDegree ≤ (rows*window+2)*d :=
  sliceMatrix_degree_const _ word _ _ (fun a => (word_length a).le) (hp v) i j

end Q484.Quant
