import Q484.Readout.TensorShear

namespace Q484.General

open Matrix

variable {ι R S : Type} [CommRing R] [CommRing S]

/-- Ordered tensor coordinates, including the empty word in degree zero. -/
def tensorMatrix (k : ℕ) (A : Matrix ι ι R) :
    Matrix (Fin k → ι) (Fin k → ι) R :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

theorem tensorMatrix_map (k : ℕ) (A : Matrix ι ι R) (f : R →+* S) :
    (tensorMatrix k A).map f = tensorMatrix k (A.map f) := by
  ext x y
  simp only [tensorMatrix, Matrix.map_apply, Matrix.of_apply, map_prod]

theorem tensorMatrix_smul (k : ℕ) (c : R) (A : Matrix ι ι R) :
    tensorMatrix k (c • A) = c ^ k • tensorMatrix k A := by
  ext x y
  simp [tensorMatrix, Finset.prod_mul_distrib]

variable [Fintype ι]

theorem tensorMatrix_pure (k : ℕ) (A : Matrix ι ι R) (v : ι → R) :
    (tensorMatrix k A).mulVec (fun w => ∏ i, v (w i)) =
      fun w => ∏ i, (A.mulVec v) (w i) := by
  funext x
  change (∑ y : Fin k → ι, (∏ i, A (x i) (y i)) * ∏ i, v (y i)) =
    ∏ i, ∑ j, A (x i) j * v j
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

theorem tensorMatrix_mul (k : ℕ) (A B : Matrix ι ι R) :
    tensorMatrix k (A * B) = tensorMatrix k A * tensorMatrix k B := by
  ext x z
  simp only [tensorMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib

variable [DecidableEq ι]

theorem tensorMatrix_one (k : ℕ) :
    tensorMatrix k (1 : Matrix ι ι R) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorMatrix]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
    rw [tensorMatrix, Matrix.of_apply, Matrix.one_apply, if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Matrix.one_apply, if_neg hi]

/-- Adjugation avoids any choice of a basis over a fraction field. -/
theorem tensorMatrix_det_ne_zero [IsDomain R] (k : ℕ) (A : Matrix ι ι R)
    (hA : A.det ≠ 0) : (tensorMatrix k A).det ≠ 0 := by
  have h := congrArg Matrix.det (tensorMatrix_mul k A A.adjugate)
  rw [Matrix.mul_adjugate, tensorMatrix_smul, tensorMatrix_one, Matrix.det_smul,
    Matrix.det_one, mul_one, Matrix.det_mul] at h
  intro hz
  rw [hz, zero_mul] at h
  exact pow_ne_zero _ (pow_ne_zero _ hA) h

end Q484.General
