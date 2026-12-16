import Q484.Readout.Continuous

namespace Q484.Readout

open Matrix

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι]

omit [Fintype σ] in
theorem pureCoordinates_smul (k : ℕ) (c : ℂ) (v : σ → ℂ) :
    pureCoordinates k (c • v) = c ^ k • pureCoordinates k v := by
  funext w
  simp [pureCoordinates, Finset.prod_mul_distrib]

noncomputable def tensorAction (k : ℕ) (A : Matrix σ σ ℂ) :
    ((Fin k → σ) → ℂ) →L[ℂ] ((Fin k → σ) → ℂ) :=
  (Matrix.of (fun x y : Fin k → σ => ∏ i, A (x i) (y i))).mulVecLin.toContinuousLinearMap

theorem tensorAction_pure (k : ℕ) (A : Matrix σ σ ℂ) (v : σ → ℂ) :
    tensorAction k A (pureCoordinates k v) = pureCoordinates k (A *ᵥ v) := by
  funext x
  change (∑ y : Fin k → σ, (∏ i, A (x i) (y i)) * ∏ i, v (y i)) =
    ∏ i, ∑ j, A (x i) j * v j
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm

theorem tensorAction_mul_pure (k : ℕ) (D B : Matrix σ σ ℂ) (v : σ → ℂ) :
    tensorAction k (D * B) (pureCoordinates k v) =
      pureCoordinates k (D *ᵥ (B *ᵥ v)) := by
  rw [tensorAction_pure, Matrix.mulVec_mulVec]

noncomputable def tensorShear (k : ℕ) (u : ι → ℂ) :
    ((Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℂ) →L[ℂ] ((Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℂ) :=
  tensorAction k (LinearMap.toMatrix' (coordinateShear u).toLinearMap)

theorem tensorShear_pure (k : ℕ) (u : ι → ℂ) (v : Unit ⊕ ι ⊕ (ι × ι) → ℂ) :
    tensorShear k u (pureCoordinates k v) = pureCoordinates k (coordinateShear u v) := by
  rw [tensorShear, tensorAction_pure, LinearMap.toMatrix'_mulVec]
  rfl

end Q484.Readout
