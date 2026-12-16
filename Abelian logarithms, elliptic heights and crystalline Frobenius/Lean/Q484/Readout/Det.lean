import Mathlib

namespace Q484.Readout

open Matrix MvPolynomial

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Readout, lines 1328–1334. Each determinant term uses one linear form per column. -/
theorem det_homogeneous (S : Matrix ι ι (MvPolynomial σ ℚ))
    (hS : ∀ i j, (S i j).IsHomogeneous 1) :
    S.det.IsHomogeneous (Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro π _
  have hprod : (∏ i, S (π i) i).IsHomogeneous (Fintype.card ι) := by
    simpa using IsHomogeneous.prod Finset.univ (fun i => S (π i) i)
      (fun _ => 1) (fun i _ => hS (π i) i)
  simpa only [map_intCast] using hprod.C_mul ((Equiv.Perm.sign π : ℤ) : ℚ)

/-- Replacing a column preserves linearity of the entries, including at singular matrices. -/
theorem neg_adjugate_mulVec_homogeneous (S : Matrix ι ι (MvPolynomial σ ℚ))
    (v : ι → MvPolynomial σ ℚ) (hS : ∀ i j, (S i j).IsHomogeneous 1)
    (hv : ∀ i, (v i).IsHomogeneous 1) (i : ι) :
    (-((S.adjugate *ᵥ v) i)).IsHomogeneous (Fintype.card ι) := by
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  apply IsHomogeneous.neg
  apply det_homogeneous
  intro j k
  by_cases hk : k = i
  · subst k
    simpa using hv j
  · simpa [Matrix.updateCol_ne hk] using hS j k

end Q484.Readout
