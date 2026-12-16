import Q484.NodeVary.StoppingTensor

namespace Q484.NodeVary

open Q484.General MvPolynomial

variable {ι θ : Type} [Fintype ι] [DecidableEq ι]
  {T : Matrix ι ι (MvPolynomial θ ℚ)}
  {L : Matrix ι ι (MvPolynomial θ ℤ)} {d : ℕ}

theorem stopping_scaled_tensor_det (k : ℕ) (hL : L.det ≠ 0) :
    (tensorMatrix k (scaledFamily L)).det ≠ 0 :=
  tensorMatrix_det_ne_zero k _ (scaledFamily_det hL)

/-- Restrict the extra scalar parameter to one before removing the denominator. -/
theorem stopping_scaled_tensor_invariance (k : ℕ) (hd : 0 < d)
    (hL : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (W : Submodule ℂ ((Fin k → ι) → ℂ))
    (stable : ∀ v ∈ W, ∀ x : Option θ → ℂ,
      ((tensorMatrix k (scaledFamily L)).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec v ∈ W) :
    ∀ v ∈ W, ∀ x : θ → ℂ,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec v ∈ W := by
  apply stopping_tensor_invariance k hd hL W
  intro v hv x
  let y : Option θ → ℂ := fun i => Option.elim i 1 x
  have h := stable v hv y
  rw [tensorMatrix_map, scaledFamily_eval] at h
  have hy : y none = 1 := rfl
  rw [hy, one_smul] at h
  rw [tensorMatrix_map]
  exact h

end Q484.NodeVary
