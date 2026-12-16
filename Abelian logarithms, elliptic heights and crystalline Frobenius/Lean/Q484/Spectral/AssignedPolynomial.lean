import Q484.Spectral.GaussianLaurent

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {A ρ : ℕ} {I H : Type} [DecidableEq I]

noncomputable def assignedPolynomial (c : Fin A → Matrix H H GaussianInt[X])
    (P : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X]) :
    Matrix (Fin A × (I × H)) (Fin A × (I × H)) GaussianInt[X] :=
  Matrix.of fun u v =>
    (if u.1 = v.1 ∧ u.2.1 = v.2.1 then c u.1 u.2.2 v.2.2 else 0) + (P * Q) u v

theorem assignedPolynomial_eval [Fintype I] [Fintype H]
    (c : Fin A → Matrix H H GaussianInt[X])
    (P : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (assignedPolynomial c P Q).map (gaussianEval f (l+m) z) =
      assignedBlocks (repeatedInput I (fun i => (c i).map (gaussianEval f (l+m) z))) +
        (P * Q).map (gaussianEval f (l+m) z) ∧
    ((P * Q).map (gaussianEval f (l+m) z)).rank ≤ ρ := by
  constructor
  · ext u v
    by_cases h : u.1 = v.1 <;> by_cases h' : u.2.1 = v.2.1 <;>
      simp [assignedPolynomial, assignedBlocks, repeatedInput, Matrix.kronecker,
        Matrix.kroneckerMap, Matrix.one_apply, h, h', gaussianEval, mul_add]
  · rw [gaussianMatrix_mul f l m z hz]
    exact (Matrix.rank_mul_le_left _ _).trans (by
      simpa using Matrix.rank_le_card_width (P.map (gaussianEval f l z)))

theorem assignedPolynomial_degree
    (c : Fin A → Matrix H H GaussianInt[X])
    (P : Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (l m : ℕ) (hc : ∀ i, entryDegreeLE (c i) (l+m))
    (hp : entryDegreeLE P l) (hq : entryDegreeLE Q m) :
    entryDegreeLE (assignedPolynomial c P Q) (l+m) := by
  intro u v
  unfold assignedPolynomial
  rw [Matrix.of_apply]
  refine (natDegree_add_le _ _).trans (max_le ?_ (entryDegree_mul hp hq u v))
  split
  · exact hc _ _ _
  · simp

end Q484.Spectral
