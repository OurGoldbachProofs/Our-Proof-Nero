import Q484.Local.WaveShear

namespace Q484.Mixed
open Q484.Local MvPolynomial

variable {T V X F L : Type} [Field F] [NormedField L] [IsUltrametricDist L]

private theorem uniform_sum_le (s : Finset T) (f : T → L) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ s, ‖f t‖ ≤ B) : ‖∑ t ∈ s, f t‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h t (Finset.mem_insert_self _ _))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu)))

/-- A common row permutation and evaluation commute with summation.
At an ultrametric place the number of summands costs no factor. -/
theorem sum_matrix (s : Finset T) (raw : T → Matrix X X (MvPolynomial V F))
    (original : T → Matrix X X L) (π : Equiv.Perm X) (σ : F →+* L) (x : V → L)
    {d : ℕ} {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (h : ∀ t ∈ s, ∀ i j, (raw t i j).totalDegree ≤ d ∧
      ‖(original t - ((waveShear π (raw t)).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ δ ∧
      ‖original t i j‖ ≤ B) :
    ∀ i j, ((∑ t ∈ s, raw t) i j).totalDegree ≤ d ∧
      ‖((∑ t ∈ s, original t) -
        ((waveShear π (∑ t ∈ s, raw t)).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ δ ∧
      ‖(∑ t ∈ s, original t) i j‖ ≤ B := by
  intro i j
  simp only [Matrix.sub_apply, Matrix.map_apply, waveShear, Matrix.submatrix_apply,
    Matrix.sum_apply, map_sum] at h ⊢
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => (h t ht i j).1),
    ?_, uniform_sum_le s _ hB (fun t ht => (h t ht i j).2.2)⟩
  rw [← Finset.sum_sub_distrib]
  exact uniform_sum_le s _ hδ (fun t ht => (h t ht i j).2.1)

end Q484.Mixed
