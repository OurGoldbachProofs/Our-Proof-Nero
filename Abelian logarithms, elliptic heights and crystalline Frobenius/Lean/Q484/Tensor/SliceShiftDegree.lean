import Q484.Smooth.WaveTransfer

namespace Q484.Tensor
open Q484.Smooth MvPolynomial

/-- Degree input to slice assembly. Only the shifts at frequencies
actually used in the station require a degree bound. -/
theorem sliceShiftDegree {F K I V : Type} [Field F] [Field K] [Fintype I]
    {m s : ℕ} (σ : F →+* K) (d : ℕ)
    (y : ℝ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix I I F)
    (shift : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr lift : Fin (m*s) × Bool → ℤ → Matrix I I F)
    (hd : ∀ t k, k ∈ waveIndices y → ∀ i j,
      (MvPolynomial.map σ (shift t (u t k) i j)).totalDegree ≤ d) :
    let op : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F) :=
      fun t z => shift t z * (corr t z).map C + (lift t z).map C
    ∀ t i j, (MvPolynomial.map σ
      (((∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op t (u t k)) +
        (c t).map C : Matrix I I (MvPolynomial V F)) i j)).totalDegree ≤ d := by
  intro op t i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  simp only [op, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add,
    map_sum, map_mul, MvPolynomial.map_C]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact hd t k hk i a

end Q484.Tensor
